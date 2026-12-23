import IGBlueprint.Lib.N66_3FinFrm
import IGBlueprint.Lib.N66_3FinHgt
import IGBlueprint.Lib.N66_3FinSpl
import IGBlueprint.Lib.N33_1FinDetCirc

/-!
# Node 66.3: the good fields of a fibre have frames

`Gdf`: the facts on one field of the fibre in one disk. `Gdf.frm`: at an observed time inside of the disk the facts `Frm` hold.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N66_1Fin (Arm trc cht)
open IGBlueprint.Lib.N43_5Fin (Grows)
open IGBlueprint.Lib.N49_3Fin (Run)
open IGBlueprint.Lib.N23_1Fin (ForceEq)
open IGBlueprint.Lib.N33_1Fin (dh)

/-- **The facts on one field of the fibre in one disk.** -/
structure Gdf (K : ℝ) (w : Word) {u : ℂ} (hu : u ∈ H) (q : Curve → Curve) (T₀ : HField → HField) (Mr : Radial → ℝ≥0 → DiskField) (s : ℕ → ℝ≥0)
    (Z : BankPair) (C : Chamber) (d : RoundCell) (M : ℕ → HField → HField) (g : HField) : Prop where
  same : geometricBanks K w u g = Z
  trv : Trv (radialTarget K w u g) (tra K w u C (d.f ∘ exchange) g)
  tame : N51_1Fin.Tame (radialTarget K w u g)
  run : Run (w.circular K u) (radialTarget K w u g)
  mean : (radialTarget K w u g).sealedMeans (w.circular K u) K 0 (w.diskConstant K u) (Mr (radialTarget K w u g))
  force : ∀ k : (w.circular K u).Idx, ForceEq (radialTarget K w u g).W ((radialTarget K w u g).gap (w.circular K u) k)
  gap : ∀ i, ∀ k : (w.circular K u).Idx, (radialTarget K w u g).gap (w.circular K u) k (s i) ∈ Ioo 0 (2 * π)
  opnT : IsOpen (H \ Sb (Bh K w u q T₀ g))
  harT : HarmonicDist (signedIn (dual K) (T₀ g)) (H \ Sb (Bh K w u q T₀ g))
  hgt : coordField hWin (rh d u) (ah d u) (chi K) (signedIn (dual K) (T₀ g)) = regular hWin ((d.b.innerWord K).mean K)
  opnM : ∀ i, IsOpen (H \ Sj (Jh K w hu q T₀ Mr (s i) (M i) g))
  harM : ∀ i, HarmonicDist (M i g) (H \ Sj (Jh K w hu q T₀ Mr (s i) (M i) g))
  oddT : ∀ i, inheritsOn (H \ Sb (Bh K w u q T₀ g)) (H \ Sj (Jh K w hu q T₀ Mr (s i) (M i) g)) (signedIn (dual K) (T₀ g)) (M i g)
  oddR : ∀ i, inheritsOn (H \ Sr (Rh K w hu Mr (s i) g)) (H \ Sj (Jh K w hu q T₀ Mr (s i) (M i) g)) (Ed K hu (Mr (radialTarget K w u g) (s i))) (M i g)
  grow : ∀ i, Grows (Sj (Jh K w hu q T₀ Mr (s i) (M i) g)) (M i g)

theorem pt_injv : Function.Injective pt := fun _ _ h => OnePoint.coe_injective h

theorem strength_circ {K : ℝ} (hK : 0 < K) (w : Word) (u : ℂ) : (w.circular K u).strength K = 0 := by
  unfold CircleWord.strength
  rw [N33_1FinDet.circ_total, chi_eq hK]
  have : Real.sqrt K ≠ 0 := (Real.sqrt_pos.2 hK).ne'
  field_simp; ring

variable {K : ℝ} {w : Word} {u : ℂ} {hu : u ∈ H} {q : Curve → Curve} {T₀ : HField → HField} {Mr : Radial → ℝ≥0 → DiskField} {s : ℕ → ℝ≥0}
    {Z : BankPair} {C : Chamber} {d : RoundCell} {M : ℕ → HField → HField} {g : HField}

/-- **The frame of a good field at an observed time.** -/
theorem Gdf.frm (h : Gdf K w hu q T₀ Mr s Z C d M g) (hK : narrow K) (hw : w.branching K) (hC : C ∈ Z.disks) (hq : ∀ Y, Arm u Y → q Y = Y.map (coverOut u))
    (ht : N66_1Fin.Tame u Z) (ho : ∃ X, Z.occupiedAt u X) (hv : d.coverValid K w u Z C) {W : ℝ≥0 → ℝ}
    (hW : Grd (radialTarget K w u g) (tra K w u C (d.f ∘ exchange) g) W) {i : ℕ} {t : ℝ≥0} (h0 : 0 < t)
    (hti : N66_2Fin.globalTime (tra K w u C (d.f ∘ exchange) g) t = s i) :
    Frm K w (d.b.innerWord K) u (rh d u) (ah d u) (H \ Sb (Bh K w u q T₀ g)) (H \ Sr (Rh K w hu Mr (s i) g)) (Sj (Jh K w hu q T₀ Mr (s i) (M i) g))
      ((radialTarget K w u g).atCut (w.circular K u) (s i)) (radialTarget K w u g).W (s i) (signedIn (dual K) (T₀ g))
      (Ed K hu (Mr (radialTarget K w u g) (s i))) (M i g) (hatX (tra K w u C (d.f ∘ exchange) g)) t (Gi (tra K w u C (d.f ∘ exchange) g) t) (W t) := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨X, ho⟩ := ho
  have hf := hv.1
  have hcht := cht hu ho hC hf
  have hconf := rh_conf hu hcht
  have hlift := ah_lift hu hcht hv.2.2.2.2
  set r := radialTarget K w u g with hr
  set j := tra K w u C (d.f ∘ exchange) g with hj
  have hs : ((s i : ℝ≥0) : ℝ≥0∞) < r.life := h.run.whole.life ▸ ENNReal.coe_lt_top
  have hWc := h.run.gen.cont
  have hA : H \ Sb (Bh K w u q T₀ g) = (fun z : ℂ => -z⁻¹) '' (H \ trc u Z) := by
    unfold Bh; rw [h.same]; exact sb_off hq ht _
  have hO : H \ Sr (Rh K w hu Mr (s i) g) = dh u '' r.residual (s i) := sr_off hu h.run.whole (s i) _ _
  have hres := (N21_1Pair.radial_residual_open h.run.whole.valid hs).1
  have hcomp : IsComp (H \ Sb (Bh K w u q T₀ g)) (rh d u '' H) := bank_comp hu ho hC hf hA
  have hsubB : rh d u '' H ⊆ H \ Sb (Bh K w u q T₀ g) := SphereTopology.isComp_subset hcomp
  have hP : ∀ z ∈ H, j.P (j.F (pt z)) = pt (rh d u z) := fun z hz => rh_pt hcht hz
  have hU : j.P '' j.C.U = pt '' (rh d u '' H) := by
    have e1 : j.C.U = j.F '' half := (N38_1Fin.frontier_strip (N15_7Fin.chart_exchange hf.1)).2.2
    rw [e1, image_image]
    show (fun x => j.P (j.F x)) '' (pt '' H) = _
    rw [image_image, image_image]
    exact image_congr hP
  have hoff : ∀ k, (w.circular K u).offset k = 0 := N51_1Fin.circ_off w K u
  refine
    { pos := hK0, ord := ?_, leg := hv.2.2.2.1.2.1, conf := hconf, lift := hlift, openA := h.opnT, subA := sdiff_subset, comp := hcomp,
      openO := ?_, subO := sdiff_subset, compO := ?_, offS := ?_, harmT := h.harT, harmR := ?_, harmM := h.harM i, grow := h.grow i,
      oddT := h.oddT i, oddR := h.oddR i, bdry := bank_heights hconf hlift h.opnT sdiff_subset hsubB h.harT h.hgt, total := ?_, some := ?_,
      gaps := ?_, ck := ⟨hu, hWc, h.run.whole.valid.2 _ hs⟩, rad := ?_, val := h.trv.hval, open' := ?_, mem := ?_, cont := hW.loc.cont t, diff := hW.loc.diff t,
      maps := hW.loc.inD t, incl := ?_, circ := ?_, tip := ?_, free := ?_ }
  · exact hw.1.1
  · rw [hO]; exact ed_open hu hres sdiff_subset
  · rw [hO]; exact rad_comp hu h.run.whole.valid h.run.whole.life hWc (s i)
  · show H \ (Sb _ ∪ Sr _) = _
    exact Set.ext fun z => ⟨fun hz => ⟨⟨hz.1, fun h1 => hz.2 (Or.inl h1)⟩, hz.1, fun h1 => hz.2 (Or.inr h1)⟩, fun hz => ⟨hz.1.1, fun h1 => h1.elim hz.1.2 hz.2.2⟩⟩
  · rw [hO]; exact (ed_harm hu hres sdiff_subset (h.mean _ hs).2.1).1
  · rw [N21_1Pair.cutWord_total]; exact N33_1FinDet.circ_total _ _ _
  · obtain ⟨k, -⟩ := h.run.marks; exact ⟨N21_1Pair.cutLabel r _ (s i) k⟩
  · intro k
    obtain ⟨k, rfl⟩ := (N21_1Pair.cutLabel r (w.circular K u) (s i)).surjective k
    have h1 := h.gap i k
    rw [N21_1Pair.cutLabel_v]
    have h2 : r.gap (w.circular K u) k (s i) = r.V k.val (s i) + 0 - r.W (s i) := by rw [← hoff k]; rfl
    rw [← hr, h2] at h1
    show _ ∈ Ioo (r.W (s i)) (r.W (s i) + 2 * π)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · exact fun p hp => rad_val hu h.run.whole.life hWc h.mean (strength_circ hK0 w u) hp
  · have h1 := hW.reg t
    rw [hU, hti, image_image, image_image] at h1
    have h2 : (fun x => j.P (j.F (pt x))) '' (H \ N29_4Fin.Kf (hatX j) t) = pt '' (rh d u '' (H \ N29_4Fin.Kf (hatX j) t)) := by
      rw [image_image]; exact image_congr fun z hz => hP z hz.1
    rw [h2, ← image_inter pt_injv] at h1
    rw [inter_comm]
    exact pt_injv.image_injective h1
  · have h1 := hW.loc.mid t
    rwa [← hW.edg, ← hW.edg] at h1
  · intro y hy
    have h1 := hW.incl t y hy
    rw [hP _ ((N29_8Fin.Fi_conf h.trv.hval t).2.mapsTo hy).1, hti] at h1
    exact pt_injv h1
  · intro y hy
    rw [hW.edg, hW.edg] at hy
    exact hW.loc.circ t y hy
  · have h1 := hW.loc.tip t
    rw [hti] at h1; exact h1
  · intro k y hy
    obtain ⟨k, rfl⟩ := (N21_1Pair.cutLabel r (w.circular K u) (s i)).surjective k
    rw [hW.edg, hW.edg] at hy
    have h1 := N66_2Fin.coreStep _ _ _ _ _ _ hW.loc _ (h.force k) t h0 y hy
    rw [hti] at h1
    have h2 : r.W (s i) + r.gap (w.circular K u) k (s i) = r.V k.val (s i) := by
      have : r.gap (w.circular K u) k (s i) = r.V k.val (s i) + (w.circular K u).offset k - r.W (s i) := rfl
      rw [this, hoff]; ring
    rw [N21_1Pair.cutLabel_v]
    rwa [← hr, h2] at h1

end IGBlueprint.Lib.N66_3Fin
