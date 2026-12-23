import IGBlueprint.Lib.N66_3FinFrb
import IGBlueprint.Lib.N66_3FinObr

/-!
# Node 66.3: the kernels in the chart of a cell

`char_chart`: the kernel of the field given a record, read in the chart of a cell. `cut_cod`: the circular word after the past is read from the code.
`gdf_ae`: on a fibre almost every field is good in the disk.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Conf)
open IGBlueprint.Lib.N24_2Fin (cod)
open IGBlueprint.Lib.N66_1Fin (trc)

/-- The covariance off a record, for tests in the cell. -/
theorem cov_chart {ρ : ℂ → ℂ} {a : ℂ → ℝ} {K : ℝ} {T : HTest → HTest} (hT : N44_2Fin.Tgt (coordField hWin ρ a (chi K)) T (fun φ => ∫ z, -chi K * a z * φ z) ρ)
    (hρ : Conf ρ) {A₀ A : Set ℂ} (h0 : IsOpen A₀) (hc : IsComp A₀ (ρ '' H)) (hA : IsOpen A) (hs : A ⊆ A₀) (φ : HTest) :
    greenCov A (T φ) (T φ) = greenCov (H ∩ ρ ⁻¹' A) φ φ := by
  have hO : IsOpen (ρ '' H) := by obtain ⟨z, -, e⟩ := hc; rw [e]; exact h0.connectedComponentIn
  rw [← hT.cov _ (hρ.hol.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H hA) inter_subset_left φ, image_inter_preimage, inter_comm]
  have hz : ∀ x ∈ A \ (A ∩ ρ '' H), T φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx.2 ⟨hx.1, image_mono φ.tsupport_subset (hT.supp φ h)⟩
  have hd : IsOpen (A \ (A ∩ ρ '' H)) := by
    have e : A \ (A ∩ ρ '' H) = A ∩ (A₀ \ ρ '' H) :=
      Set.ext fun x => ⟨fun h => ⟨h.1, hs h.1, fun h1 => h.2 ⟨h.1, h1⟩⟩, fun h => ⟨h.1, fun h1 => h.2.2 h1.2⟩⟩
    rw [e]; exact hA.inter (N4_5J.isOpen_diff_comp h0 hc)
  exact LQGMetric.GM.zeroGFFTestCov_union_eq_left (union_sdiff_cancel inter_subset_left).symm (hA.inter hO) hd disjoint_sdiff_right hz hz

/-- **The kernel in the chart of the cell.** -/
theorem char_chart {J : Measure HField} {ρ : ℂ → ℂ} {a : ℂ → ℝ} {K : ℝ} (hρ : Conf ρ) (ha : Lift H ρ a) {𝒢 : MeasurableSpace HField} {M : HField → HField}
    {A₀ A : HField → Set ℂ} (h0 : ∀ᵐ g ∂J, IsOpen (A₀ g) ∧ IsComp (A₀ g) (ρ '' H)) (hA : ∀ᵐ g ∂J, IsOpen (A g)) (hs : ∀ g, A g ⊆ A₀ g)
    (hch : ∀ φ : HTest, ∀ᵐ g ∂J, condExp 𝒢 J (fun x : HField => cis (x φ)) g = charGaussian (M g φ) (greenCov (A g) φ φ)) (φ : HTest) :
    ∀ᵐ g ∂J, condExp 𝒢 J (fun x : HField => cis (coordField hWin ρ a (chi K) x φ)) g =
      charGaussian (coordField hWin ρ a (chi K) (M g) φ) (greenCov (H ∩ ρ ⁻¹' A g) φ φ) := by
  obtain ⟨T, hT⟩ := tgtG K hρ ha
  have e1 : (fun x : HField => cis (coordField hWin ρ a (chi K) x φ)) = cis (∫ z, -chi K * a z * φ z) • fun x : HField => cis (x (T φ)) := funext fun x => by
    rw [hT.val, cis_two]; rfl
  rw [e1]
  refine (condExp_smul _ _ _).trans ?_
  filter_upwards [hch (T φ), h0, hA] with x a1 a2 a3
  show cis _ * _ = _
  rw [a1, cov_chart hT hρ a2.1 a2.2 a3 (hs x), hT.val]
  unfold charGaussian cis
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- **The circular word after the past is read from the code.** -/
theorem cut_cod {r r' : Radial} (h : r ∈ N21_3.Cset) (hl : r.life = ⊤) (h' : r' ∈ N21_3.Cset) (hl' : r'.life = ⊤) {s : ℝ≥0} (e : cod s r = cod s r')
    (a : CircleWord) : r.atCut a s = r'.atCut a s := by
  have h1 := congrArg N21_1Pair.decodeRadial e
  rw [N24_2Fin.decode_cod h hl, N24_2Fin.decode_cod h' hl'] at h1
  have h2 : r.W s = r'.W s := by
    have := congrFun (congrArg Radial.W h1) s
    simpa [N24_2Fin.stp] using this
  have h3 : ∀ i, r.V i s = r'.V i s := fun i => by
    have := congrFun (congrFun (congrArg Radial.V h1) i) s
    simpa [N24_2Fin.stp] using this
  unfold Radial.atCut
  rw [h2]; congr 2; funext i; rw [h3]

variable {K : ℝ} {w : Word} {u : ℂ} {hu : u ∈ H} {q : Curve → Curve} {T₀ : HField → HField} {Mr : Radial → ℝ≥0 → DiskField} {s : ℕ → ℝ≥0}
    {Z : BankPair} {J : Measure HField} {C : Chamber} {d : RoundCell}

/-- The part which the banks leave open, on the fibre. -/
theorem Fib.off (f : Fib K w hu q T₀ Mr s Z J) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) :
    ∀ᵐ g ∂J, IsOpen (H \ Sb (Bh K w u q T₀ g)) ∧ IsComp (H \ Sb (Bh K w u q T₀ g)) (rh d u '' H) := by
  obtain ⟨X, ho⟩ := f.occ
  filter_upwards [f.same, f.ban.2.2] with g h1 h2
  refine ⟨h2.1, bank_comp hu ho hC hf ?_⟩
  unfold Bh; rw [h1]; exact sb_off f.arm f.tame _

/-- **Almost every field of the fibre is good in the disk.** -/
theorem Fib.gdf (f : Fib K w hu q T₀ Mr s Z J) (hK : 0 < K) (hC : C ∈ Z.disks) (hv : d.coverValid K w u Z C)
    (hL : HasLawOn J (d.coverField K u) ((d.b.innerWord K).field K)) {M : ℕ → HField → HField}
    (hM : ∀ i, ∀ᵐ g ∂J, let y := Jh K w hu q T₀ Mr (s i) (M i) g
      IsOpen (H \ Sj y) ∧ HarmonicDist (M i g) (H \ Sj y) ∧
        inheritsOn (H \ Sb y.1.1) (H \ Sj y) (signedIn (dual K) (T₀ g)) (M i g) ∧
        inheritsOn (H \ Sr y.1.2) (H \ Sj y) (Ed K hu (Mr (radialTarget K w u g) (s i))) (M i g) ∧ N43_5Fin.Grows (Sj y) (M i g)) :
    ∀ᵐ g ∂J, Gdf K w hu q T₀ Mr s Z C d M g := by
  have := f.prob
  obtain ⟨X, ho⟩ := f.occ
  have hcht := N66_1Fin.cht hu ho hC hv.1
  have hconf := rh_conf hu hcht
  have hlift := ah_lift hu hcht hv.2.2.2.2
  have hoff := f.off hC hv.1
  have hfun : d.coverField K u = coordField hWin (rh d u) (ah d u) (chi K) := funext fun g => coverField_chart hK hu hcht hv.2.2.2.2.1 g
  have hgt := bank_mean (F := Bh K w u q T₀) (T := fun g => signedIn (dual K) (T₀ g)) (A := fun g => H \ Sb (Bh K w u q T₀ g)) hconf hlift
    (measurable_snd.comp_aemeasurable f.ban.1) (N30_2Ker.readSigma_le _) f.ban.2.1
    (hoff.mono fun g hg => ⟨hg.1, SphereTopology.isComp_subset hg.2, hg.2⟩) (hfun ▸ hL)
  filter_upwards [f.same, f.trv, f.rad, ae_all_iff.2 f.gap, f.ban.2.2, hgt, ae_all_iff.2 hM] with g b1 b2 b3 b4 b5 b6 b7
  exact
    { same := b1, trv := b2 C hC _ (N15_7Fin.chart_exchange hv.1.1), tame := b3.1, run := b3.2.1, mean := b3.2.2.1, force := b3.2.2.2, gap := b4,
      opnT := b5.1, harT := b5.2, hgt := b6, opnM := fun i => (b7 i).1, harM := fun i => (b7 i).2.1, oddT := fun i => (b7 i).2.2.1,
      oddR := fun i => (b7 i).2.2.2.1, grow := fun i => (b7 i).2.2.2.2 }

end IGBlueprint.Lib.N66_3Fin
