import IGBlueprint.Lib.N66_3FinCho
import IGBlueprint.Lib.N66_3FinFst

/-!
# Node 66.3, `CellStep`

`cellStep`: on a fibre of the banks the path in a disk, in the clock of its capacity, collapses onto the graph path of the field of the cell.
The kernels at the observed times are those of `Fib.ker`, read in the chart of the cell; their means are the force means by `Gdf.frm` and `Frm.fe`,
and the integer at the edges is read from the code by `Frm.num`. The conclusion is `Oba.graph`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_5Fin (word)
open IGBlueprint.Lib.N29_8Fin (Fi bR)
open IGBlueprint.Lib.N24_2Fin (cod)
open IGBlueprint.Lib.N66_2Fin (globalTime)

theorem cellStep : CellStep := by
  intro K w u hu hK hw q T₀ Mr s Z J hs hsd f C hC d hv hL
  have hJ := f.prob
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨X₀, ho⟩ := f.occ
  have hcht := N66_1Fin.cht hu ho hC hv.1
  have hconf := rh_conf hu hcht
  have hlift := ah_lift hu hcht hv.2.2.2.2
  have hoff := f.off hC hv.1
  have hF := N15_7Fin.chart_exchange hv.1.1
  have hfun : d.coverField K u = coordField hWin (rh d u) (ah d u) (chi K) := funext fun g => coverField_chart hK0 hu hcht hv.2.2.2.2.1 g
  obtain ⟨E, hE⟩ := tgtG K hconf hlift
  choose M hMm hMa hMc hMi using f.ker
  have hgdf := f.gdf hK0 hC hv hL hMi
  set v := d.b.innerWord K with hvd
  set F : SphereMap := d.f ∘ exchange with hFd
  let r := radialTarget K w u
  let j := tra K w u C F
  let Tm : ℕ → HField → ℝ≥0 := fun i g => Function.invFun (globalTime (j g)) (s i)
  let G : Set HField := {g | g ∈ Gr r j C F ∧ Gdf K w hu q T₀ Mr s Z C d M g}
  have hGr : ∀ᵐ g ∂J, g ∈ Gr r j C F := by
    filter_upwards [hgdf] with g hg using ⟨hg.trv, hg.tame.cset, hg.tame.life, rfl, rfl⟩
  have hG : ∀ᵐ g ∂J, g ∈ G := by filter_upwards [hGr, hgdf] with g h1 h2 using ⟨h1, h2⟩
  have hO := (oba_of f.path hGr hF hs hsd).mono (G' := G) (fun g hg => hg.1) hG
  -- the driver
  let W : HField → ℝ≥0 → ℝ := fun g => Classical.epsilon fun W => Grd (r g) (j g) W
  have hW : ∀ g ∈ G, Grd (r g) (j g) (W g) := fun g hg => Classical.epsilon_spec (p := fun W => Grd (r g) (j g) W) (hg.1.1.grd hu)
  -- the frames
  let R : ℕ → HField → HField := fun i g => Ed K hu (Mr (r g) (s i))
  have hfrm : ∀ i, ∀ g ∈ G, (∃ t, 0 < t ∧ globalTime (j g) t = s i) →
      Frm K w v u (rh d u) (ah d u) (H \ Sb (Bh K w u q T₀ g)) (H \ Sr (Rh K w hu Mr (s i) g)) (Sj (Jh K w hu q T₀ Mr (s i) (M i) g))
        ((r g).atCut (w.circular K u) (s i)) (r g).W (s i) (signedIn (dual K) (T₀ g)) (R i g) (M i g) (hatX (j g)) (Tm i g) (Gi (j g) (Tm i g)) (W g (Tm i g)) :=
    fun i g hg ⟨t, ht, h1⟩ => by
      have e : Tm i g = t := by
        show Function.invFun (globalTime (j g)) (s i) = t
        rw [← h1]; exact Function.leftInverse_invFun (hW g hg).loc.clock.injective t
      rw [e]
      exact hg.2.frm hK hw hC f.arm f.tame ⟨X₀, ho⟩ hv (hW g hg) ht h1
  -- the number at the edges
  let P : ℕ → HField → ℤ → Prop := fun i g => Lm K (word (rh d u ∘ Fi (hatX (j g)) (Tm i g)) (Ta (hatX (j g)) (Tm i g) (ah d u)) (chi K) (R i g))
    ((hatX (j g)).edge .left (Tm i g)) ((hatX (j g)).edge .right (Tm i g)) (W g (Tm i g))
  have hP : ∀ i, ∀ g ∈ G, (∃ t, 0 < t ∧ globalTime (j g) t = s i) → P i g (Classical.epsilon (P i g)) := fun i g hg hE =>
    Classical.epsilon_spec (hfrm i g hg hE).lim
  have hp : (0:ℝ) < K - 4 := by linarith [hK.1]
  have hmeas : Measurable (d.coverField K u) := hfun ▸ hE.meas
  have hloc := N7_1F.locInt_mean K v
  have hgff : GFF J (d.coverField K u) (v.mean K) := by
    refine N22_1Fin.gff_map (h := id) (P := gffLaw hWin (v.mean K)) hloc (N25_2.gff_gffLaw N7_1F.hWin_adm hloc) hJ hmeas ?_
    rw [Measure.map_id]; exact hL.2
  refine hO.graph (K := K) (w := v) (p := K - 4) (f := d.coverField K u) (W := W) (n := fun i g => -Classical.epsilon (P i g))
    (ℋ := fun i => readSigma J (Jh K w hu q T₀ Mr (s i) (M i))) (M := fun i g => coordField hWin (rh d u) (ah d u) (chi K) (M i g))
    (D := fun i g => H ∩ rh d u ⁻¹' (H \ Sj (Jh K w hu q T₀ Mr (s i) (M i) g))) ?_ ?_ hp (fun e => ?_) hgff
  · refine
      { legal := hv.2.2.2.1.2.1, pos := hK0, gff := ⟨_, hgff⟩, strict := fun g hg => hg.1.1.hstrict, drv := fun g hg => (hW g hg).drv,
        cont := fun g hg => (hW g hg).loc.driver, zero := fun g hg => (hW g hg).loc.start.1, num := ?_, fine := fun i => ?_,
        le := fun i => N30_2Ker.readSigma_le _, mM := fun i => hE.meas.comp (hMm i), char := fun i φ => ?_, mean := fun i g hg hEi φ hφ => ?_ }
    · intro i g hg g' hg' hEi e _
      obtain ⟨hEi', hT, hη⟩ := hO.det i g hg g' hg' hEi e
      have F1 := hfrm i g hg hEi
      have F2 := hfrm i g' hg' hEi'
      rw [← cut_cod hg.1.2.1 hg.1.2.2.1 hg'.1.2.1 hg'.1.2.2.1 e] at F2
      have hWW : W g (Tm i g) = W g' (Tm i g') := by
        have h1 : W g (Tm i g) = W g' (Tm i g) := drv_det hg.1.1.hstrict hg'.1.1.hstrict (hW g hg).drv (hW g' hg').drv (hW g hg).loc.driver (hW g' hg').loc.driver
          ((hW g hg).loc.start.1.trans (hW g' hg').loc.start.1.symm) hη
        rw [h1]; exact congrArg (W g') hT
      have htr : (hatX (j g)).track (Tm i g) = (hatX (j g')).track (Tm i g') := by
        rw [track_of hη]; exact congrArg (hatX (j g')).track hT
      have hnum := F1.num F2 htr hWW (lr_cod hg.1.2.1 hg.1.2.2.1 hg'.1.2.1 hg'.1.2.2.1 e).1
      show -Classical.epsilon (P i g) = -Classical.epsilon (P i g')
      rw [show P i g = P i g' from funext fun n => propext (hnum n)]
    · exact N26_1Fin.readSigma_mono (f := fun y : (((Side → Curve) × HField) × ((N21_1Pair.RadialCode × Curve) × HField)) × HField => y.1.2.1.1)
        (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))) (ae_of_all _ fun _ => rfl)
    · have h1 := char_chart (K := K) hconf hlift (A₀ := fun g => H \ Sb (Bh K w u q T₀ g)) (A := fun g => H \ Sj (Jh K w hu q T₀ Mr (s i) (M i) g)) hoff
        ((hMi i).mono fun g hg => hg.1) (fun g => sdiff_subset_sdiff_right subset_union_left) (hMc i) φ
      rw [hfun]; exact h1
    · have F1 := hfrm i g hg hEi
      refine ⟨?_, F1.cov hφ⟩
      have h1 := F1.fe (hP i g hg hEi) hφ
      exact_mod_cast h1
  · refine ⟨fun g hg => ⟨W g, (hW g hg).loc.driver.continuousOn, funext fun t => ?_⟩, fun i g => inter_subset_left, fun i => ?_, fun i => ?_, fun i g hg hEi => ?_⟩
    · show W g t = W g ((hatX (j g)).cap t)
      rw [hg.1.1.hcap]
    · filter_upwards [hMi i] with g hg using hconf.hol.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H hg.1
    · filter_upwards [hMi i] with g hg using hE.harm _ hg.1 sdiff_subset _ hg.2.1
    · have F1 := hfrm i g hg hEi
      rw [N29_4Fin.ext_eq F1.val]
      exact fun z hz => ⟨hz.1, F1.subV ⟨z, hz, rfl⟩⟩
  · have h1 : -2 < v.cum e 0 := hv.2.2.2.1.2.1.2 e 0 le_rfl
    have h2 : v.cum e 0 ≤ K / 2 - 4 := hv.2.2.2.1.2.2.1 e 0 le_rfl
    exact ⟨by linarith, by linarith⟩

end IGBlueprint.Lib.N66_3Fin
