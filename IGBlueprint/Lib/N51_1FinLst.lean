import IGBlueprint.Lib.N51_1FinLaw
import IGBlueprint.Lib.N51_1FinCel
import IGBlueprint.Lib.N73_1FinTwo

/-!
# Node 51.1: `LawStep`

`lawStep`: the law in the disc (`law_disk`), pulled back to the field of the word. The record is the coded path to the first full fusion
with the readings of the field off the closure of the domain; it gives the past and the field off the closure of the cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_1Pair (decodeRadial)
open IGBlueprint.Lib.N24_2Fin (cod stp decode_cod dm_cod stp_W stp_V)
open IGBlueprint.Lib.N11_1Rep (Tix tst)
open IGBlueprint.Lib.N49_3Fin (Run toH)

variable {K : ℝ} {w : Word} {u : ℂ}

/-- The pair of the target. -/
def pr (K : ℝ) (w : Word) (u : ℂ) (g : HField) : DiskPair := (radialTarget K w u g, diskTargetField K u g)

theorem pr_law (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    HasLawOn (w.field K) (pr K w u) (diskK K 0 (w.diskConstant K u) (w.circular K u)) :=
  ((h35 K w hK.1 hw half (pt 0) pole id N17_2Close.stripChart_id).2.1 u hu).1.2.2.2.2.1

/-- The same code gives the same time and the same path to that time. -/
theorem code_eq {r r' : Radial} (h : Tame r) (h' : Tame r') {t t' : ℝ≥0} (he : (t, cod t r) = (t', cod t' r')) :
    t = t' ∧ stp t r = stp t r' := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
  replace h1 : t = t' := h1
  subst h1
  replace h2 : cod t r = cod t r' := h2
  exact ⟨rfl, by rw [← decode_cod h.cset h.life, ← decode_cod h'.cset h'.life, h2]⟩

theorem sdr_cod {a : CircleWord} {r : Radial} (h : Tame r) :
    sdr a (r.firstFull a, cod (r.firstFull a) r) = r.fusionSide a := by
  have e : ∀ i, (decodeRadial (cod (r.firstFull a) r)).gap a i (r.firstFull a) = r.gap a i (r.firstFull a) := fun i => by
    rw [decode_cod h.cset h.life]
    unfold Radial.gap
    rw [stp_W le_rfl, stp_V le_rfl]
  unfold sdr Radial.fusionSide Radial.fullFusion
  simp only [e]
  split_ifs <;> rfl

/-- **`LawStep`.** -/
theorem lawStep : LawStep := by
  intro h35 K w hK hw q hq
  obtain ⟨ε, M, hC⟩ := ctx hK hw hq
  obtain ⟨Z, hZ, hZe, hG⟩ := law_disk hw.1.1 hq hC
  obtain ⟨hm, hL⟩ := pr_law h35 hK hw hq
  have hG' := hG
  rw [← hL] at hG'
  have hP := N73_1Fin.given_pull hm hG'
  have hae : ∀ᵐ g ∂w.field K, (Tame (radialTarget K w q g) ∧ Run (w.circular K q) (radialTarget K w q g)) ∧
      Z (pr K w q g) = ((radialTarget K w q g).firstFull (w.circular K q),
        cod ((radialTarget K w q g).firstFull (w.circular K q)) (radialTarget K w q g)) := by
    have h1 := hC.pair
    rw [← hL] at h1 hZe
    filter_upwards [ae_of_ae_map hm h1, ae_of_ae_map hm hZe] with g a1 a2
    exact ⟨⟨a1.1, a1.2.1⟩, a2⟩
  refine ⟨Rcd × (Tix → ℝ), inferInstance, inferInstance, _, fun z => sdr (w.circular K q) z.1, _,
    (meas_sdr _).comp measurable_fst, hP, hae, ?_⟩
  rintro g ⟨⟨hT, hR⟩, hz⟩
  refine ⟨?_, ?_⟩
  · show sdr _ (Z (pr K w q g)) = _
    rw [hz]; exact sdr_cod hT
  rintro g' ⟨⟨hT', hR'⟩, hz'⟩ he
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
  replace h1 : Z (pr K w q g) = Z (pr K w q g') := h1
  have h3 := h1
  rw [hz, hz'] at h3
  obtain ⟨h4, h5⟩ := code_eq hT hT' h3
  have hdom : points (oW (Z (pr K w q g))) = D \ closure ((radialTarget K w q g).dom ((radialTarget K w q g).firstFull (w.circular K q))) := by
    rw [points_oW, hz]
    show D \ closure (N24_2Fin.dm _ _) = _
    rw [dm_cod hT.cset hT.life]
  refine ⟨?_, ?_⟩
  · show ((radialTarget K w q g).arc ((radialTarget K w q g).firstFull (w.circular K q))).map (diskToHalf q) =
      ((radialTarget K w q g').arc ((radialTarget K w q g').firstFull (w.circular K q))).map (diskToHalf q)
    rw [← h4, ← arc_stp _ (radialTarget K w q g), h5, arc_stp]
  · have hc : Fusion.cell (fusedAt K w g q) =
        toH q '' (radialTarget K w q g).dom ((radialTarget K w q g).firstFull (w.circular K q)) := cell_eq hT hR.gen hR.whole hq _
    rw [hc]
    refine off_reads K hq fun i hi => ?_
    have h7 := congrFun h2 i
    have hi1 : tsupport (dt hq (tst i) : ℂ → ℝ) ⊆ points (oW (Z (pr K w q g))) := by rw [hdom]; exact hi
    have hi2 : tsupport (dt hq (tst i) : ℂ → ℝ) ⊆ points (oW (Z (pr K w q g'))) := by rw [← h1]; exact hi1
    replace h7 : rdn (fun i : Tix => dt hq (tst i)) (fun x => oW (Z x)) Prod.snd (pr K w q g) i =
      rdn (fun i : Tix => dt hq (tst i)) (fun x => oW (Z x)) Prod.snd (pr K w q g') i := h7
    unfold rdn at h7
    rw [ite_eq_left hi1, ite_eq_left hi2] at h7
    exact h7

end IGBlueprint.Lib.N51_1Fin
