import IGBlueprint.Lib.N50_2FinYMes

/-!
# Node 50.2, step `LowStep`: the typical marks with a generic factor

`typ_gen`: a list of typical marks. For almost every factor `l`, almost surely, for each disk `C` of the future with the point `y` and each scaled disk of
the past: the field and the block of the disk of the past are good for the norm of the coordinate of `plq C + l v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin.LowY

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Two flw Fit dsa inR lawR prj swp law_swp measurable_swp raw rwa' disk_ex same_window dl)
open Function (invFunOn)
open TopologicalSpace (denseSeq)

theorem plq_same {k : ℝ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i : ℕ} {l : Lens} {y u : ℂ} (G : Geo k q L R c) (hl : Fit k (L i) (R i) l)
    (hy : y ∈ points (l.window (q i))) (hu : u ∈ H) : plq l (q i) y u = plq (dsa k (q i) y (L i) (R i)) (q i) y u := by
  have e := prj_same G hl hy
  have hb := (prj_conf G hl).2
  have m1 : invFunOn (prj l (q i)) H y ∈ H := Function.invFunOn_mem (hb.surjOn hy)
  have hr : (‖invFunOn (prj l (q i)) H y‖ * u : ℂ) ∈ H :=
    N36_2Fin.Scl.smul_H (norm_pos_iff.2 fun e => by rw [e] at m1; exact lt_irrefl (0:ℝ) m1) hu
  unfold plq
  rw [e hr, inv_congr e hb hy]

theorem typ_gen (I : Inp) {K : ℝ} (hK : narrow K) {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {u₀ : ℂ} (S : Sites q u₀) (T : ∀ i, Two (dual K) (q i) (L i) (R i))
    {Ψ : HField → Prop} (hΨ : ∀ᵐ g ∂(criticalPair K).field K, Ψ g) (y : ℂ) {u v : ℂ} (hu : u ∈ H) (hv : v ≠ 0) :
    ∀ᵐ r ∂(volume : Measure ℂ), ∀ᵐ h ∂plaw (sd (dual K)), ∀ i j (C l : Lens), Fit (dual K) (L i h) (R i h) C → y ∈ points (C.window (q i)) →
      l.atWalls (dual K) (wls (L j h) (R j h)) .left → l.scaled → plq C (q i) y u + r * v ∈ points (l.window (q j)) →
        Good K Ψ ‖invFunOn (prj l (q j)) H (plq C (q i) y u + r * v)‖⁻¹ (l.lowerField (dual K) (q j) (wallSection (dual K) (L j) id h)) ∧
          l.lowerBlock (q j) (ctr (dual K) h) = pairedFill K (l.lowerField (dual K) (q j) (wallSection (dual K) (L j) id h)) := by
  have hk := flw hK.1
  have hF := N48_3Fin.fill_dev hK.1 I.h362
  obtain ⟨B, mB, b1, b2⟩ := bad_set hF (by linarith [hK.1]) hΨ
  have g1 := N36_2Fin.geo_ae I.h343 I.h344 hk S T
  have g2 : ∀ᵐ h ∂plaw (sd (dual K)), Geo (dual K) q (L · (swp (dual K) h)) (R · (swp (dual K) h)) (ctr (dual K) (swp (dual K) h)) := by
    rw [← law_swp hk] at g1
    exact ae_of_ae_map (measurable_swp hk).aemeasurable g1
  have g3 : ∀ᵐ h ∂plaw (sd (dual K)), ∀ j, N48_1Fin.Past K (plainFill K) (q j) (L j) (R j) h :=
    ae_all_iff.2 fun j => N48_1Fin.past_ae I.h344 hK hF.cont (T j)
  have g4 : ∀ᵐ r ∂(volume : Measure ℂ), ∀ i j n, ∀ᵐ h ∂plaw (sd (dual K)), h ∈ inR (dual K) (q i) y → swp (dual K) h ∈ inR (dual K) (q j) (denseSeq ℂ n) →
      plq (dsa (dual K) (q i) y (L i h) (R i h)) (q i) y u + r * v ∈
          points ((dsa (dual K) (q j) (denseSeq ℂ n) (L j (swp (dual K) h)) (R j (swp (dual K) h))).window (q j)) →
        (‖invFunOn (prj (dsa (dual K) (q j) (denseSeq ℂ n) (L j (swp (dual K) h)) (R j (swp (dual K) h))) (q j)) H
          (plq (dsa (dual K) (q i) y (L i h) (R i h)) (q i) y u + r * v)‖⁻¹, glo (dual K) (q j) (denseSeq ℂ n) (L j) (R j) h) ∉ B :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun n => gen_two I hK (T i) (T j) y (denseSeq ℂ n) hu hv mB b2
  filter_upwards [g4] with r hr
  filter_upwards [g1, g2, g3, ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun n => hr i j n] with h G G' P hh i j C l hC hy hl hs hw
  obtain ⟨N, -, -, -, -, H'⟩ := (P j).lens hK
  obtain ⟨F₁, e₁, e₂⟩ := H' l hl hs
  refine ⟨?_, e₂⟩
  set D := dl l (-N - 1) with hD
  have pD : prj D (q j) = prj l (q j) := by unfold N36_2Fin.prj; rw [hD, N36_2Fin.project_dl]
  have wD : D.window (q j) = l.window (q j) := N48_1Fin.window_dl _ _ _
  obtain ⟨n, n1, n2⟩ := N36_2Fin.exists_dsa (i := j) (L := (L · (swp (dual K) h))) (R := (R · (swp (dual K) h))) G' F₁
  have d1 := disk_ex (i := j) (L := (L · (swp (dual K) h))) (R := (R · (swp (dual K) h))) G' n1
  have hn : denseSeq ℂ n ∈ points (D.window (q j)) := by rw [n2]; exact d1.2
  have eF := prj_same (i := j) (L := (L · (swp (dual K) h))) (R := (R · (swp (dual K) h))) G' F₁ hn
  have cF := (prj_conf (i := j) (L := (L · (swp (dual K) h))) (R := (R · (swp (dual K) h))) G' F₁).2
  have eU := N36_2Fin.uns_same (i := j) (L := (L · (swp (dual K) h))) (R := (R · (swp (dual K) h))) hk G' F₁ d1.1 n2 (wallSection (dual K) (L j) id (swp (dual K) h))
  have eg : l.lowerField (dual K) (q j) (wallSection (dual K) (L j) id h) = glo (dual K) (q j) (denseSeq ℂ n) (L j) (R j) h := by
    rw [e₁, eU]; rfl
  have ep := plq_same (i := i) (L := (L · h)) (R := (R · h)) G hC hy hu
  have hy' := (same_window (i := i) (L := (L · h)) (R := (R · h)) G hC hy).1
  have hw' : plq C (q i) y u + r * v ∈ points (D.window (q j)) := by rw [wD]; exact hw
  have mt : invFunOn (prj l (q j)) H (plq C (q i) y u + r * v) ∈ H := by
    rw [← pD]; exact Function.invFunOn_mem (cF.surjOn hw')
  refine b1 _ _ (inv_pos.2 (norm_pos_iff.2 fun e => by rw [e] at mt; exact lt_irrefl (0:ℝ) mt)) ?_
  have h5 := hh i j n hy' n1 (by rw [← ep, ← n2]; exact hw')
  rw [eg, ← pD, inv_congr eF cF hw', ep]
  exact h5

end IGBlueprint.Lib.N50_2Fin.LowY
