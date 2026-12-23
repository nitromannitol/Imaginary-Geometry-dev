import IGBlueprint.Lib.N50_2FinIgn

/-!
# Node 50.2: the step `InnStep`

`innStep`: given the walls of the two labels and the two depths, the field of the common disk of a clean host has the law of the word of the depths.

For the field with the exchanged colours the second label is the first mark. `ir_law` gives there the conditional law of the field after the cut, given the
walls of the two labels, the cut and the boundary data. The cut determines the driver at the cut (`idt_drv`), so it determines the depths. By node 63.1 the
pair of the depths and the field is typical, so the boundary data are those of the word of the depths (`imn_law`). This law depends on the depths only, so it
is the conditional law given the walls and the depths (`icn_law`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N34_5Fin (wls)
open IGBlueprint.Lib.N36_2Fin (flw swp inR lawR enc dcd meas_enc meas_dcd dcd_enc flp)
open IGBlueprint.Lib.N48_2Fin (Env AA RR gG Fh PE EE kap)
open IGBlueprint.Lib.N63_1Fin (Dep wd)

variable {K : ℝ}

/-- The code of the walls of two labels. -/
def en2 (w : Walls × Walls) := (enc w.1, enc w.2)

theorem en2_meas : Measurable en2 := (meas_enc.comp measurable_fst).prodMk (meas_enc.comp measurable_snd)

theorem de2_meas : Measurable fun s : ((N28_2Fin.RayStd × N28_2Fin.RayStd) × (N28_2Fin.RayStd × N28_2Fin.RayStd)) => ((dcd s.1, dcd s.2) : Walls × Walls) :=
  (meas_dcd.comp measurable_fst).prodMk (meas_dcd.comp measurable_snd)

/-- **The step `InnStep`.** -/
theorem innStep : InnStep := by
  intro I K z L R hK hR i j hij
  obtain ⟨F, q, L', R', a, b, V, hM, ha, hb, e1, e2, e3, e4⟩ := ien_env I hK hij (hR.two i) (hR.two j)
  obtain ⟨E₀, hEm, hE, hG⟩ := N28_3.exists_boundary_good_set
  have hEm' := imE_meas (K := K) hEm
  have hIgn := ign_ae I hK hR hEm' (fun e he => imn_typ hEm hE he) V ha hb e1 e2 e3 e4
  have hmp := inn_swp V (ihb_ae V ha hb e1 e2 e3 e4)
  have hq := hmp.quasiMeasurePreserving
  have hfin := fin_R hK (z i) (z j)
  set P := lawR (dual K) (z i) (z j) with hP
  set S := swp (dual K) with hS
  let e : PlaneField → Side → ℝ := fun h => edr K (plainFill K) b q L' R' a b (S h)
  let f : PlaneField → HField := fun h => fdr K (plainFill K) b q L' R' a b (S h)
  have he : AEMeasurable e P := (edr_meas V b a b).comp_quasiMeasurePreserving hq
  have hf : AEMeasurable f P := (fdr_meas V b hM).comp_quasiMeasurePreserving hq
  have hW : AEMeasurable (wal2 L R i j) P := by
    have w1 : AEMeasurable (fun h => wls (L i h) (R i h)) (plaw (sd (dual K))) := (V.ee_read b b b).1.congr (by
      filter_upwards [e1, e2] with h h1 h2; show wls (L' b h) (R' b h) = _; rw [h1, h2])
    have w2 : AEMeasurable (fun h => wls (L j h) (R j h)) (plaw (sd (dual K))) := (V.ee_read b a b).1.congr (by
      filter_upwards [e3, e4] with h h1 h2; show wls (L' a h) (R' a h) = _; rw [h1, h2])
    exact (w1.prodMk w2).restrict
  have hGv : Given P (Rci K (plainFill K) b q L' R' a b ∘ S) (Fh K (plainFill K) b q L' R' a b ∘ S) fun t => kap K t.2.2 := by
    have h1 := ir_law V hM b
    rw [← hmp.map_eq] at h1
    exact N27_1Fin.given_pull hmp.measurable h1
  obtain ⟨κ₀, hκ, k1, k2⟩ := icn_law (P := P) (W := fun h => en2 (wal2 L R i j h)) (en2_meas.comp_aemeasurable hW) he hf hGv
    (C := {h | (hst K z L R h i j).clean}) hIgn
    (fun x gx y gy exy => by
      obtain ⟨u1, -⟩ := Prod.mk.inj exy
      obtain ⟨u2, u3⟩ := Prod.mk.inj u1
      have u2' := inn_enc gx.cj' gy.cj' u2
      have u3' := inn_enc gx.ci' gy.ci' u3
      show (enc (wls (L i x) (R i x)), enc (wls (L j x) (R j x))) = (enc (wls (L i y) (R i y)), enc (wls (L j y) (R j y)))
      rw [gx.hub.wz, gx.hub.wu, gy.hub.wz, gy.hub.wu, u2', u3'])
    (fun x gx y gy exy hx => gy.cln (inn_enc gx.ci gy.ci (Prod.mk.inj exy).1) hx)
    (φ := fun x => nmv (wdr K (plainFill K) b q L' R' a b (S x))) (fun x => nmv_meas _)
    (fun x gx y gy exy hx => by
      obtain ⟨u1, u2⟩ := Prod.mk.inj exy
      have u3 : AA K (plainFill K) b q L' R' a b (S x) = AA K (plainFill K) b q L' R' a b (S y) := (Prod.mk.inj u2).1
      have hy : (hst K z L R y i j).clean := by
        have u4 := inn_enc gx.ci' gy.ci' (Prod.mk.inj u1).2
        exact gy.cln (by rw [gx.hub.wz, gy.hub.wz, u4]) hx
      have u5 : wdr K (plainFill K) b q L' R' a b (S x) = wdr K (plainFill K) b q L' R' a b (S y) := by
        rw [gx.drv, gy.drv]
        exact gx.drv_same gy hx hy (by rw [← gx.cut_eq, ← gy.cut_eq]; exact u3)
      refine ⟨funext fun s => ?_, ?_⟩
      · show (AA K (plainFill K) b q L' R' a b (S y)).endImage s - wdr K (plainFill K) b q L' R' a b (S y) =
          (AA K (plainFill K) b q L' R' a b (S x)).endImage s - wdr K (plainFill K) b q L' R' a b (S x)
        rw [u3, u5]
      · show nmv (wdr K (plainFill K) b q L' R' a b (S y)) _ = nmv (wdr K (plainFill K) b q L' R' a b (S x)) _
        rw [u5]; rfl)
    hEm' (fun x gx hx => by
      show (edr K (plainFill K) b q L' R' a b (S x), fdr K (plainFill K) b q L' R' a b (S x)) ∈ _
      rw [gx.dpt, gx.fie]; exact gx.typ hx) (lde K)
    (fun x gx hx h => by
      have hd : Dep (e x) := by
        show Dep (edr K (plainFill K) b q L' R' a b (S x)); rw [gx.dpt]; exact gx.dep hx
      rw [lde_eq hd]
      exact imn_law hd hEm hE hG h)
  have hWe : AEMeasurable (fun h => (wal2 L R i j h, e h)) P := hW.prodMk he
  refine ⟨e, f, fun s => κ₀ (en2 s.1, s.2), ?_, ?_, ?_⟩
  · refine icn_code hWe (a := fun s : (Walls × Walls) × (Side → ℝ) => (en2 s.1, s.2)) (b := fun s => ((dcd s.1.1, dcd s.1.2), s.2))
      ((en2_meas.comp measurable_fst).prodMk measurable_snd) ((de2_meas.comp measurable_fst).prodMk measurable_snd) ?_ k1
    filter_upwards [hIgn] with h g
    show (((dcd (enc (wls (L i h) (R i h))), dcd (enc (wls (L j h) (R j h)))) : Walls × Walls), e h) = _
    rw [dcd_enc g.ci, dcd_enc g.cj]; rfl
  · have hv : AEMeasurable (fun h => (hst K z L R h i j).v) P := by
      have h1 := (((V.given_gG b a).2.1.mono_ac (N48_2Fin.pe_ac b a b)).comp_quasiMeasurePreserving hq)
      refine h1.congr ?_
      filter_upwards [hIgn] with h g using g.fld_eq
    have r1 : Recovers P (fun h => (en2 (wal2 L R i j h), (hst K z L R h i j).v)) fun h => (e h, f h) := by
      refine N32_3Fin.recovers_std (std_R (dual K) (z i) (z j)) ((en2_meas.comp_aemeasurable hW).prodMk hv) (he.prodMk hf) hIgn fun x gx y gy exy => ?_
      obtain ⟨u1, u2⟩ := Prod.mk.inj exy
      have u4 := inn_enc gx.cj gy.cj (Prod.mk.inj u1).2
      have v1 : gG K b q L' R' a (S x) = gG K b q L' R' a (S y) := by rw [gx.fld_eq, gy.fld_eq]; exact u2
      have v2 : AA K (plainFill K) b q L' R' a b (S x) = AA K (plainFill K) b q L' R' a b (S y) := by
        rw [gx.cut_eq, gy.cut_eq]
        have u5 : (hst K z L R x i j).qV = (hst K z L R y i j).qV := by
          show value (InverseOn ((diskAt (dual K) (wls (L j x) (R j x)) .left (z i - z j)).chartAt (z j) ∘ exchange) half (pt (z i))) =
            value (InverseOn ((diskAt (dual K) (wls (L j y) (R j y)) .left (z i - z j)).chartAt (z j) ∘ exchange) half (pt (z i)))
          rw [u4]
        show (pairedFill K (hst K z L R x i j).v).byLabel (hst K z L R x i j).qV = (pairedFill K (hst K z L R y i j).v).byLabel (hst K z L R y i j).qV
        rw [u5]; exact congrArg (fun v => (pairedFill K v).byLabel _) u2
      have v3 : wdr K (plainFill K) b q L' R' a b (S x) = wdr K (plainFill K) b q L' R' a b (S y) := by unfold wdr; rw [v1, v2]
      refine Prod.ext (funext fun s => ?_) ?_
      · show edr K (plainFill K) b q L' R' a b (S x) s = edr K (plainFill K) b q L' R' a b (S y) s
        unfold edr; rw [v2, v3]
      · show fdr K (plainFill K) b q L' R' a b (S x) = fdr K (plainFill K) b q L' R' a b (S y)
        unfold fdr Fh; rw [v1, v2, v3]
    obtain ⟨-, ψ, hψ, hψe⟩ := r1
    exact ⟨hW.prodMk hv, fun s => ψ (en2 s.1, s.2), hψ.comp ((en2_meas.comp measurable_fst).prodMk measurable_snd), hψe⟩
  · filter_upwards [hIgn, k2] with h g h2 hc
    refine ⟨g.dpt, g.fie, ?_⟩
    have h3 : e h = depth (hst K z L R h i j) := g.dpt
    refine (h2 hc).trans ?_
    rw [h3, lde_eq (g.dep hc)]; rfl

end IGBlueprint.Lib.N50_2Fin

