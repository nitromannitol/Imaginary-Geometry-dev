import IGBlueprint.Lib.N37_4FinBnkPlaC
import IGBlueprint.Lib.N37_4FinCrdPln

/-!
# Node 37.4: `PlaneMeet` from `LensFit`

`plane_good`: for the sample of the plane, almost surely `RdGood` holds for every index which fits to the first ray. The proof is fibre by fibre
of the first ray (`fib_meets`), and goes back to the sample by the Borel set of `meas_good`. `planeMeet : LensFit → PlaneMeet`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (RayPath rayDecode)
open IGBlueprint.Lib.N29_7Fin (Clean Fine sheet_zero)
open IGBlueprint.Lib.N29_8Fin (Smp gr nu exists_smp banks FibreData)
open IGBlueprint.Lib.N29_8Plane (exists_std exists_fibres ae_fst back we wj)
open QuantumZipper (H)

variable {i : Cix} {e e' : PlaneRay}

/-- An index which fits to a ray fits to each ray with the same trace, and the charts are the same. -/
theorem fits_same (h : Fine e) (h' : Fine e') (hη : ∀ t, e.η t = e'.η t) (hf : i.Fits e) : i.Fits e' ∧ i.phi e = i.phi e' := by
  obtain ⟨h1, -, h2, -⟩ := Cix.same h h' (fun t _ => hη t) hf.fresh
  obtain ⟨-, -, h3, -⟩ := frc_same h h' (fun t _ => hη t) hf.fresh
  refine ⟨⟨fun u hu => ?_, ?_, fun u hu => ?_⟩, h1⟩
  · rw [← hη, ← hη]; exact hf.fresh u hu
  · rw [← h3]; exact hf.pos
  · rw [← hη, ← h2]; exact hf.tail u hu

/-- The bad samples of an index. -/
theorem exists_bad (p : Seed) (θ : Fin 2 → ℝ) (hi : i.Ok) {G : Fld i.N.middle.inside → Curve} (hG : Measurable G) {G₀ : Set RayPath}
    (hm : MeasurableSet G₀) (hg : ∀ s ∈ G₀, (rayDecode s).generated) :
    ∃ (Λ : RayPath → ℂ → ℂ) (α : RayPath → ℂ → ℝ) (N : Set (RayPath × N29_8Plane.Fib)), (∀ s ∈ G₀, Brs (i.phi (rayDecode s)) (Λ s) (α s)) ∧ MeasurableSet N ∧
      ∀ z : RayPath × N29_8Plane.Fib, z ∈ N ↔ z.1 ∈ G₀ ∧
        ¬ RdGood p θ i G (i.phi (rayDecode z.1)) (Λ z.1) (α z.1) z.2.2.1 (rayDecode z.2.1).η := by
  obtain ⟨Λ, α, hB, hR⟩ := exists_rawM p hi hm hg
  have h1 := (meas_good p θ hi hG hg hR).compl
  set S : Set (RayPath × N29_8Plane.Fib) := Prod.fst ⁻¹' G₀ with hS
  have hSm : MeasurableSet S := measurable_fst hm
  set f : S → G₀ × RayPath × PlaneField := fun w => (⟨w.1.1, w.2⟩, w.1.2.1, w.1.2.2.1) with hf
  have hfm : Measurable f := ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)).prodMk
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe))))
  refine ⟨Λ, α, Subtype.val '' (f ⁻¹' _), hB, hSm.subtype_image (hfm h1), fun z => ?_⟩
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, hw⟩
  · rintro ⟨h2, h3⟩
    exact ⟨⟨z, h2⟩, h3, rfl⟩

/-- The reading is good at the sample `z` for the index, if it fits. -/
def GoodAt (p : Seed) (θ : Fin 2 → ℝ) (i : Cix) (G : Fld i.N.middle.inside → Curve) (z : RayPath × N29_8Plane.Fib) : Prop :=
  i.Fits (rayDecode z.1) → ∀ L α, Brs (i.phi (rayDecode z.1)) L α →
    RdGood p θ i G (i.phi (rayDecode z.1)) L α z.2.2.1 (rayDecode z.2.1).η

/-- **From the fibres to the sample**, for one index. -/
theorem joint_good (hLF : LensFit) {p : Seed} {θ : Fin 2 → ℝ} (hp : p.good) (hk : p.q < 4) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ))
    (hw : (Word.adjacent (wl p θ) (wr p θ)).ready) (hi : i.Ok) {G : Fld i.N.middle.inside → Curve}
    (hG : atOpening i.N p.q (Word.adjacent (wl p θ) (wr p θ)) G) {ν : Measure RayPath} [IsProbabilityMeasure ν]
    {κ : Kernel RayPath N29_8Plane.Fib} [IsMarkovKernel κ] {G₀ : Set RayPath} (hG₀ : G₀ ∈ ae ν) (hGm : MeasurableSet G₀)
    (hGF : ∀ s ∈ G₀, FibreData (κ s) p (θ 0) (θ 1) (rayDecode s) (fun y => rayDecode y.1) (fun y => y.2.1) fun t y => y.2.2 t) :
    ∀ᵐ z ∂(ν ⊗ₘ κ), GoodAt p θ i G z := by
  have hgen : ∀ s ∈ G₀, (rayDecode s).generated := fun s hs => (hGF s hs).clean.fine.gen
  obtain ⟨Λ, α, N, hB, hN, hNe⟩ := exists_bad p θ hi hG.1 hGm hgen
  have k1 : ∀ᵐ z ∂(ν ⊗ₘ κ), z.1 ∈ G₀ := ae_fst (q := fun s => s ∈ G₀) hG₀
  have k2 : ∀ᵐ z ∂(ν ⊗ₘ κ), κ z.1 {y | (z.1, y) ∈ N} = 0 → z ∉ N := back hN.nullMeasurableSet
  filter_upwards [k1, k2] with z b1 b2
  intro hf L α' hL
  have F := hGF z.1 b1
  have := F.prob
  obtain ⟨y, hy⟩ := F.pair.exists
  have b3 : κ z.1 {y | (z.1, y) ∈ N} = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [fib_meets hLF hp hk hd hw hi hG F hy.part hf (hB _ b1)] with y b4 b5
    exact ((hNe _).1 b5).2 b4
  have b6 := b2 b3
  rw [hNe] at b6
  obtain ⟨c1, c2, -⟩ := phi_facts hi (hgen _ b1)
  exact rdGood_brs hi c1 c2 (hB _ b1) hL (not_not.1 fun h => b6 ⟨b1, h⟩)

/-- **The sample of the plane**: the reading is good for all indices which fit. -/
theorem plane_good (hLF : LensFit) {p : Seed} {θ : Fin 2 → ℝ} (hp : p.good) (hk : p.q < 4) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ))
    (hw : (Word.adjacent (wl p θ) (wr p θ)).ready) {G : (i : Cix) → Fld i.N.middle.inside → Curve} (hG : Graphs p θ G)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray} {e : Ω → Fin 2 → PlaneRay} {j : Ω → Fin 2 → ℤ}
    (S : Smp P p θ h γ e j) :
    ∀ᵐ x ∂P, ∀ i : Cix, i.Ok → i.Fits (e x 0) → ∀ L α, Brs (i.phi (e x 0)) L α →
      RdGood p θ i (G i) (i.phi (e x 0)) L α (gr p h j x) (nu e j x).η := by
  have h1 := @N29_2Closed.n29_1_of @N27_5Closed.n27_5 N28_2Proof.n28_2
  have h2 := @N29_2Closed.n29_2_of @N27_5Closed.n27_5 N28_2Proof.n28_2
  obtain ⟨R, γ', hR, hRe, hstd, S'⟩ := exists_std S
  obtain ⟨ν, κ, Z, hν, hκ, hZ, hdis, hread, hF⟩ := exists_fibres h1 h2
    (@N29_5Closed.n29_5_of @N27_5Closed.n27_5 N28_2Proof.n28_2) banks S' hstd hd
  obtain ⟨G₀, hG₀, hGm, hGF⟩ := hF.exists_measurable_mem
  have a1 : ∀ᵐ z ∂(ν ⊗ₘ κ), ∀ i ∈ {i : Cix | i.Ok}, GoodAt p θ i (G i) z :=
    (ae_ball_iff countable_cix).2 fun i hi => joint_good hLF hp hk hd hw hi (hG i hi) hG₀ hGm hGF
  rw [← hdis] at a1
  have h3 : ∀ᵐ x ∂P.map R, ∀ i : Cix, i.Ok → i.Fits (we x 0) → ∀ L α, Brs (i.phi (we x 0)) L α →
      RdGood p θ i (G i) (i.phi (we x 0)) L α (gr p Prod.fst wj x) (nu we wj x).η := by
    filter_upwards [ae_of_ae_map hZ.aemeasurable a1, hread] with x h4 h5
    intro i hi
    have h6 := h4 i hi
    unfold GoodAt at h6
    rw [h5.1, h5.2.1, h5.2.2] at h6
    exact h6
  filter_upwards [ae_of_ae_map hR.aemeasurable h3, hRe] with x h4 h5
  rw [h5] at h4
  exact h4

/-- The adjacent word of the two weights is ready. -/
theorem wts_ready {p : Seed} {θ : Fin 2 → ℝ} (hW : Wts p θ) : (Word.adjacent (wl p θ) (wr p θ)).ready := by
  obtain ⟨hp, hk, hq, h0, h1⟩ := hW
  have hσ : 0 < p.σ := N29_2.seed_sigma_pos hp hq
  have hlam : 0 < lam p.q := N9_5Fin.lam_pos hk.1
  have hw := (lt_div_iff₀ hσ).1 h1
  exact N5_2.ready_of_legal (N7_1.legal_adj
    (by unfold wl; have := div_pos (sub_pos.2 hw) hlam; linarith)
    (by unfold wr; have := div_pos (mul_pos h0 hσ) hlam; linarith))

/-- **The step in the plane.** -/
theorem planeMeet (hLF : LensFit) : PlaneMeet := by
  intro p θ hW G hG Ω _ P h γ hg
  obtain ⟨hp, hk, hq, hd⟩ := id hW
  obtain ⟨e₀, j, S⟩ := exists_smp hp hq hg
  filter_upwards [plane_good hLF hp hq hd (wts_ready hW) hG S, S.frozen, S.nice, S.nu_fine] with x h1 h2 h3 h4 e he hs i hi hf L α hB s hs' z hz hr
  have h5 : e.sequence = (e₀ x 0).sequence := hs.symm.trans h2.1
  have h6 : e.tipLog = (e₀ x 0).tipLog := by
    rw [← sheet_zero he p 0, ← sheet_zero (h3 0).2 p 0, h5]
  have h7 : ∀ t, e.η t = (e₀ x 0).η t := fun t => by rw [← he.exp, ← (h3 0).2.exp, h6]
  obtain ⟨h8, h9⟩ := fits_same he (h3 0).2 h7 hf
  rw [h2.2.2] at hr
  have h10 := (h1 i hi h8 L α (h9 ▸ hB)).2 s hs' z hz
  rw [← h9] at h10
  have h11 := h10 hr
  have h12 : (fun u => Complex.exp ((sheets p (θ 1) ((γ x 0).companion (γ x 1)) 0).pos u)) = (nu e₀ j x).η := by
    rw [h2.2.1, sheet_zero h4 p (θ 1)]
    exact funext fun u => h4.exp u
  rw [h12]
  exact h11

end IGBlueprint.Lib.N37_4Fin
