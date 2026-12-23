import IGBlueprint.Lib.N35_3FinRebFldB

/-!
# Node 35.3: the change of target at a common cut

`rebaseLift35`: at a cut which lies on both branches the driver, the marks, the field and the inverse maps of the two
branches correspond under one automorphism of the disk, with explicit lifts of all angles.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

namespace Reb

/-- The path properties of a branch with word `a`. -/
structure Good (r : Radial) (a : CircleWord) : Prop where
  full : Full r
  cW : Continuous r.W
  w0 : r.W 0 = a.w
  v0 : ∀ i : a.Idx, r.V i.val 0 = a.v i
  gap : ∀ (i : a.Idx) (T : ℝ≥0), ChartPath.GapOn (fun s => r.W s.toNNReal) (fun s => r.gap a i s.toNNReal) T

theorem good_ae {K : ℝ} {w : Word} (hK : 4 < K) {v : ℂ} (hiv : interiorGraph K w v) :
    ∀ᵐ h ∂w.field K, Good (radialTarget K w v h) (w.circular K v) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨ha, -, -, -, hlaw, hfull⟩ := hiv
  have h1 : (diskK K 0 (w.diskConstant K v) (w.circular K v)).map Prod.fst
      = radial K (0/Real.sqrt K) (w.circular K v) :=
    ((Classical.epsilon_spec (p := DiskKernels K 0 (w.diskConstant K v))
      (N21_1Pair.exists_diskKernels_all K 0 _ hK0)).2 _ ha.1).1.1
  have h2 := hlaw.1.fst
  have h3 : (w.field K).map (fun h => radialTarget K w v h) = radial K (0/Real.sqrt K) (w.circular K v) := by
    rw [← h1, ← hlaw.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hlaw.1]
    rfl
  have h4 := N24_1.ae_radial_solves_all (μ := 0/Real.sqrt K) hK0 ha
  rw [← h3] at h4
  filter_upwards [ae_of_ae_map h2 h4, hfull] with h hh hf
  exact ⟨hf, hh.2.1, hh.2.2.2.1, hh.2.2.2.2.1, fun i T => hh.2.2.2.2.2 i T (by rw [hf.1]; exact le_top)⟩

variable {v u : ℂ} {K : ℝ} {w : Word} {r r2 : Radial} {p σ : ℝ≥0}

theorem offset_zero (i : (w.circular K v).Idx) : (w.circular K v).offset i = 0 := by
  have h : (w.circular K v).turns i = 0 := circular_turns w K v _ (List.get_mem _ _)
  unfold CircleWord.offset
  rw [h, Int.cast_zero, mul_zero]

theorem start_eq (hv : v ∈ H) (hu : u ∈ H) (h1 : Good r (w.circular K v)) (h2 : Good r2 (w.circular K u)) :
    r2.W 0 = lift35 (ang0 v u) (cen0 v u) (r.W 0) := by
  rw [h1.w0, h2.w0, circ_pull hv hu w K]
  rfl

/-- The words at a common cut. -/
theorem word_rebase (hv : v ∈ H) (hu : u ∈ H) (hne : u ≠ v) (h1 : Good r (w.circular K v))
    (h2 : Good r2 (w.circular K u)) (ha : tgt v u ∈ radialDomain r.W p)
    (hcut : radialCut35 r2 u σ = radialCut35 r v p) :
    r2.atCut (w.circular K u) σ = pull35 (ang r.W (tgt v u) (ang0 v u) p) (cen r.W (tgt v u) (ang0 v u) p)
      (r.atCut (w.circular K v) p) := by
  obtain ⟨hC, hclk, -⟩ := chain_of_cut h1.full h2.full hv hu hne h1.cW h2.cW ha hcut (start_eq hv hu h1 h2)
  have hp : (p:ℝ) ∈ Icc 0 (p:ℝ) := right_mem_Icc.2 p.2
  have hs : (clk r.W (tgt v u) p).toNNReal = σ := by rw [← hclk, Real.toNNReal_coe]
  have hd := hC.driver_eq p hp
  rw [hs, Real.toNNReal_coe] at hd
  have hw := circ_pull hv hu w K
  have hlen : (w.circular K u).data.length = (w.circular K v).data.length := by
    rw [hw]
    exact List.length_map _
  have hget : ∀ (i : ℕ) (hi : i < (w.circular K u).data.length) (hj : i < (w.circular K v).data.length),
      (w.circular K u).data[i] = (lift35 (ang0 v u) (cen0 v u) ((w.circular K v).data[i]).1,
        ((w.circular K v).data[i]).2) := by
    intro i hi hj
    have h3 : (w.circular K u).data = (w.circular K v).data.map
        fun x => (lift35 (ang0 v u) (cen0 v u) x.1, x.2) := congrArg CircleWord.data hw
    rw [List.getElem_of_eq h3 hi, List.getElem_map]
  have hmark : ∀ (i : ℕ) (hi : i < (w.circular K u).data.length) (hj : i < (w.circular K v).data.length),
      r2.V i σ = lift35 (ang r.W (tgt v u) (ang0 v u) p) (cen r.W (tgt v u) (ang0 v u) p) (r.V i p) := by
    intro i hi hj
    have g1 := h1.gap ⟨i, hj⟩ p
    have g2 := h2.gap ⟨i, hi⟩ σ
    rw [hclk] at g2
    have e1 : ∀ s, r.W s + r.gap (w.circular K v) ⟨i, hj⟩ s = r.V i s := fun s => by
      show r.W s + (r.V i s + _ - r.W s) = _
      rw [offset_zero]
      ring
    have e2 : ∀ s, r2.W s + r2.gap (w.circular K u) ⟨i, hi⟩ s = r2.V i s := fun s => by
      show r2.W s + (r2.V i s + _ - r2.W s) = _
      rw [offset_zero]
      ring
    have h0 : r2.W 0 + r2.gap (w.circular K u) ⟨i, hi⟩ (0:ℝ).toNNReal =
        lift35 (ang0 v u) (cis (-ang0 v u) * tgt v u) (r.W 0 + r.gap (w.circular K v) ⟨i, hj⟩ (0:ℝ).toNNReal) := by
      rw [Real.toNNReal_zero, e1, e2]
      have h3 : r.V i 0 = ((w.circular K v).data[i]).1 := h1.v0 ⟨i, hj⟩
      have h4 : r2.V i 0 = ((w.circular K u).data[i]).1 := h2.v0 ⟨i, hi⟩
      rw [h3, h4, hget i hi hj]
      rfl
    have h5 := hC.mark_eq g1 g2 h0 p hp
    rw [hs, Real.toNNReal_coe, e1, e2] at h5
    exact h5
  have hdata : (r2.atCut (w.circular K u) σ).data = (pull35 (ang r.W (tgt v u) (ang0 v u) p)
      (cen r.W (tgt v u) (ang0 v u) p) (r.atCut (w.circular K v) p)).data := by
    refine List.ext_getElem ?_ fun i hi hj => ?_
    · show (List.ofFn _).length = ((List.ofFn _).map _).length
      rw [List.length_map, List.length_ofFn, List.length_ofFn, hlen]
    · have hi' : i < (w.circular K u).data.length := by
        have : i < (List.ofFn fun i : (w.circular K u).Idx =>
          (r2.V i.val σ, (w.circular K u).ρ i, (w.circular K u).turns i)).length := hi
        rwa [List.length_ofFn] at this
      have hj' := hlen ▸ hi'
      simp only [Radial.atCut, pull35, List.getElem_map, List.getElem_ofFn]
      have h3 := hget i hi' hj'
      refine Prod.ext (hmark i hi' hj') ?_
      show (((w.circular K u).data[i]).2.1, ((w.circular K u).data[i]).2.2) =
        (((w.circular K v).data[i]).2.1, ((w.circular K v).data[i]).2.2)
      rw [h3]
  calc r2.atCut (w.circular K u) σ = ⟨r2.W σ, (r2.atCut (w.circular K u) σ).data⟩ := rfl
    _ = _ := by rw [hd, hdata]; rfl

end Reb

/-- The change of target at a common cut, with explicit lifts. -/
theorem rebaseLift35 : RebaseLift35 := by
  intro K w hK hw v u hv hu hne hiv hiu
  filter_upwards [Reb.good_ae hK hiv, Reb.good_ae hK hiu] with h h1 h2
  intro r r2 p σ ha hcut
  have ha' : Reb.tgt v u ∈ radialDomain r.W p := ha
  obtain ⟨hC, -, hdom⟩ := Reb.chain_of_cut h1.full h2.full hv hu hne h1.cW h2.cW ha' hcut (Reb.start_eq hv hu h1 h2)
  refine ⟨Reb.ang r.W (Reb.tgt v u) (Reb.ang0 v u) p, Reb.cen r.W (Reb.tgt v u) (Reb.ang0 v u) p,
    Reb.cen_mem ha' _ le_rfl, Reb.word_rebase hv hu hne h1 h2 ha' hcut, ?_, ?_,
    Reb.inv_rebase hv hu h1.full h2.full h1.cW h2.cW ha' hdom⟩
  · rw [Reb.mob_zero, Reb.mob_cen, Reb.pos, Real.toNNReal_coe]
    rfl
  · rw [(circular35 K w hK hw u hu).2.2, (circular35 K w hK hw v hv).2.2]
    exact Reb.field_rebase K hv hu h1.cW h2.cW ha' hdom h

end IGBlueprint.Lib.N35_3
