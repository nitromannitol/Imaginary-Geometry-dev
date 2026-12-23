import IGBlueprint.Lib.N69_2FinPcs
import IGBlueprint.Lib.N66_3FinCel
import IGBlueprint.Lib.N66_3FinPie

/-!
# Node 69.2, `GapStep`: a cell without the rules of the banks

`Cel K u Z C d`: the part of `RoundCell.coverValid` which the proof of 66.3 uses in one disk: the chart fits, the lift of its argument, the word is legal and
its partial sums are at most critical. **`cel_piece`**: on a fibre of the banks, if the field of the cell has the law of its word, the piece of the lifted path
is the graph path of the field of the cell. The proofs of `cel_gdf`, `cel_frm`, `cel_path` are those of `Fib.gdf`, `Gdf.frm`, `cellStep` of 66.3.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N66_3Fin
open IGBlueprint.Lib.N66_1Fin (Arm trc cht)
open IGBlueprint.Lib.N43_5Fin (Grows word)
open IGBlueprint.Lib.N49_3Fin (Run)
open IGBlueprint.Lib.N23_1Fin (ForceEq)
open IGBlueprint.Lib.N33_1Fin (dh)
open IGBlueprint.Lib.N29_8Fin (Fi bR)
open IGBlueprint.Lib.N24_2Fin (cod)
open IGBlueprint.Lib.N66_2Fin (globalTime)

/-- **A cell of the disk `C`**, without the rules on its data. -/
structure Cel (K : ℝ) (u : ℂ) (Z : BankPair) (C : Chamber) (d : RoundCell) : Prop where
  fits : Z.fits C d.f
  lift : Lift H (localCoord ((d.projected u).chart u)) (d.projected u).arg
  leg : (d.b.innerWord K).legal
  fil : ∀ s r, 0 ≤ r → (d.b.innerWord K).cum s r ≤ crit K

variable {K : ℝ} {w : Word} {u : ℂ} {hu : u ∈ H} {q : Curve → Curve} {T₀ : HField → HField} {Mr : Radial → ℝ≥0 → DiskField} {s : ℕ → ℝ≥0}
    {Z : BankPair} {J : Measure HField} {C : Chamber} {d : RoundCell}

/-- **Almost every field of the fibre is good in the disk.** -/
theorem cel_gdf (f : Fib K w hu q T₀ Mr s Z J) (hK : 0 < K) (hC : C ∈ Z.disks) (hv : Cel K u Z C d)
    (hL : HasLawOn J (d.coverField K u) ((d.b.innerWord K).field K)) {M : ℕ → HField → HField}
    (hM : ∀ i, ∀ᵐ g ∂J, let y := Jh K w hu q T₀ Mr (s i) (M i) g
      IsOpen (H \ Sj y) ∧ HarmonicDist (M i g) (H \ Sj y) ∧
        inheritsOn (H \ Sb y.1.1) (H \ Sj y) (signedIn (dual K) (T₀ g)) (M i g) ∧
        inheritsOn (H \ Sr y.1.2) (H \ Sj y) (Ed K hu (Mr (radialTarget K w u g) (s i))) (M i g) ∧ N43_5Fin.Grows (Sj y) (M i g)) :
    ∀ᵐ g ∂J, Gdf K w hu q T₀ Mr s Z C d M g := by
  have := f.prob
  obtain ⟨X, ho⟩ := f.occ
  have hcht := N66_1Fin.cht hu ho hC hv.fits
  have hconf := rh_conf hu hcht
  have hlift := ah_lift hu hcht hv.lift
  have hoff := f.off hC hv.fits
  have hfun : d.coverField K u = coordField hWin (rh d u) (ah d u) (chi K) := funext fun g => coverField_chart hK hu hcht hv.lift.1 g
  have hgt := bank_mean (F := Bh K w u q T₀) (T := fun g => signedIn (dual K) (T₀ g)) (A := fun g => H \ Sb (Bh K w u q T₀ g)) hconf hlift
    (measurable_snd.comp_aemeasurable f.ban.1) (N30_2Ker.readSigma_le _) f.ban.2.1
    (hoff.mono fun g hg => ⟨hg.1, SphereTopology.isComp_subset hg.2, hg.2⟩) (hfun ▸ hL)
  filter_upwards [f.same, f.trv, f.rad, ae_all_iff.2 f.gap, f.ban.2.2, hgt, ae_all_iff.2 hM] with g b1 b2 b3 b4 b5 b6 b7
  exact
    { same := b1, trv := b2 C hC _ (N15_7Fin.chart_exchange hv.fits.1), tame := b3.1, run := b3.2.1, mean := b3.2.2.1, force := b3.2.2.2, gap := b4,
      opnT := b5.1, harT := b5.2, hgt := b6, opnM := fun i => (b7 i).1, harM := fun i => (b7 i).2.1, oddT := fun i => (b7 i).2.2.1,
      oddR := fun i => (b7 i).2.2.2.1, grow := fun i => (b7 i).2.2.2.2 }

/-- **The frame of a good field at an observed time.** -/
theorem cel_frm {M : ℕ → HField → HField} {g : HField} (h : Gdf K w hu q T₀ Mr s Z C d M g) (hK : narrow K) (hw : w.branching K) (hC : C ∈ Z.disks) (hq : ∀ Y, Arm u Y → q Y = Y.map (coverOut u))
    (ht : N66_1Fin.Tame u Z) (ho : ∃ X, Z.occupiedAt u X) (hv : Cel K u Z C d) {W : ℝ≥0 → ℝ}
    (hW : Grd (radialTarget K w u g) (tra K w u C (d.f ∘ exchange) g) W) {i : ℕ} {t : ℝ≥0} (h0 : 0 < t)
    (hti : N66_2Fin.globalTime (tra K w u C (d.f ∘ exchange) g) t = s i) :
    Frm K w (d.b.innerWord K) u (rh d u) (ah d u) (H \ Sb (Bh K w u q T₀ g)) (H \ Sr (Rh K w hu Mr (s i) g)) (Sj (Jh K w hu q T₀ Mr (s i) (M i) g))
      ((radialTarget K w u g).atCut (w.circular K u) (s i)) (radialTarget K w u g).W (s i) (signedIn (dual K) (T₀ g))
      (Ed K hu (Mr (radialTarget K w u g) (s i))) (M i g) (hatX (tra K w u C (d.f ∘ exchange) g)) t (Gi (tra K w u C (d.f ∘ exchange) g) t) (W t) := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨X, ho⟩ := ho
  have hf := hv.fits
  have hcht := cht hu ho hC hf
  have hconf := rh_conf hu hcht
  have hlift := ah_lift hu hcht hv.lift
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
    { pos := hK0, ord := ?_, leg := hv.leg, conf := hconf, lift := hlift, openA := h.opnT, subA := sdiff_subset, comp := hcomp,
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

/-- **In a cell the path is the graph path of the field of the cell**, in the clock of the capacity. -/
theorem cel_path (hK : narrow K) (hw : w.branching K) (hs : Function.Injective s) (hsd : DenseRange s) (f : Fib K w hu q T₀ Mr s Z J) (hC : C ∈ Z.disks)
    (hv : Cel K u Z C d) (hL : HasLawOn J (d.coverField K u) ((d.b.innerWord K).field K)) :
    ∀ᵐ g ∂J, ∃ Y : Stage, (hatX (tra K w u C (d.f ∘ exchange) g)).collapse Y ∧ Y.generated ∧
      graphPath K (d.b.innerWord K) (d.coverField K u g) = Y.path := by
  have hJ := f.prob
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨X₀, ho⟩ := f.occ
  have hcht := N66_1Fin.cht hu ho hC hv.fits
  have hconf := rh_conf hu hcht
  have hlift := ah_lift hu hcht hv.lift
  have hoff := f.off hC hv.fits
  have hF := N15_7Fin.chart_exchange hv.fits.1
  have hfun : d.coverField K u = coordField hWin (rh d u) (ah d u) (chi K) := funext fun g => coverField_chart hK0 hu hcht hv.lift.1 g
  obtain ⟨E, hE⟩ := tgtG K hconf hlift
  choose M hMm hMa hMc hMi using f.ker
  have hgdf := cel_gdf f hK0 hC hv hL hMi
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
      exact cel_frm hg.2 hK hw hC f.arm f.tame ⟨X₀, ho⟩ hv (hW g hg) ht h1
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
      { legal := hv.leg, pos := hK0, gff := ⟨_, hgff⟩, strict := fun g hg => hg.1.1.hstrict, drv := fun g hg => (hW g hg).drv,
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
  · have h1 : -2 < v.cum e 0 := hv.leg.2 e 0 le_rfl
    have h2 : v.cum e 0 ≤ K / 2 - 4 := hv.fil e 0 le_rfl
    exact ⟨by linarith, by linarith⟩

/-- **The piece of the lifted path in a cell.** -/
theorem cel_piece (hK : narrow K) (hw : w.branching K) (hs : Function.Injective s) (hsd : DenseRange s) (f : Fib K w hu q T₀ Mr s Z J) (hC : C ∈ Z.disks)
    (hv : Cel K u Z C d) (hL : HasLawOn J (d.coverField K u) ((d.b.innerWord K).field K)) :
    ∀ᵐ g ∂J, C.piece (fullLift K w u g) = (N47_2Fin.jointGraph ((K, d.b.innerWord K), d.coverField K u g)).map (d.f ∘ exchange) := by
  have hch := N15_7Fin.chart_exchange hv.fits.1
  have hj := graph_joint (by linarith [hK.1] : 0 < K) hv.leg
  rw [← hL.2] at hj
  filter_upwards [cel_path hK hw hs hsd f hC hv hL, f.trv, ae_of_ae_map hL.1 hj] with g ⟨Y, g1, g2, g3⟩ g4 g5
  have g6 := pieceStep _ _ (g4 C hC _ hch) hch Y g1 g2
  rw [← g3, g5] at g6
  exact g6

end IGBlueprint.Lib.N69_2Fin
