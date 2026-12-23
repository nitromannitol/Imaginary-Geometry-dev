import IGBlueprint.Lib.N62_5FinKer
import IGBlueprint.Lib.N62_5FinPul

/-!
# Node 62.5: the field in the slit, given the record

`fiber_law`: if the characters of the field are the ones given the ray, then the field in the slit has the law of the data of the slit.
**`lawStep : LawStep`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (fib gc integral_fib integrable_cis given_of_fibers condExp_readSigma readSigma_mono_of)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR measurable_decR decR_encR)
open IGBlueprint.Lib.N62_2Fin (Hyd pas indexStep)
open IGBlueprint.Lib.N62_7Fin (slit_valid)
open IGBlueprint.Lib.N59_2Fin (hf ext)
open InteractingSLE (fillH)

/-- **The law in the slit.** -/
theorem fiber_law {κ : Measure HField} [IsProbabilityMeasure κ] {m : HField} {a : Arrival} (hk : flowing a.k) (hb : a.b.valid)
    (hc : Core a (hvalue m))
    (h1 : ∀ φ : HTest, ∫ ω : HField, cis (ω φ) ∂κ = charGaussian (m φ) (greenCov (H \ a.stem.finiteTrace) φ φ))
    (hm : HarmonicDist m (H \ a.stem.finiteTrace)) :
    κ.map (fun g => pullAdd hWin (hf a.stem) (fun v => a.θ * chi a.k - chi a.k * a.stem.hydroArg v) g) = a.slitData.law := by
  have hH := hc.hyd
  have hv := slit_valid hc.slit hb
  have hcf : N42_1Fin.Conf (hf a.stem) := ⟨hH.near.diff, hH.bij.injOn, fun v hv => (hH.bij.mapsTo hv).1⟩
  have hi : hf a.stem '' H = ext a.stem := hH.bij.image_eq
  have hcl := (N59_2Fin.isCompact_slit hH.sub).isClosed
  have hsub : hf a.stem '' H ⊆ H \ a.stem.finiteTrace := by rw [hi]; exact N59_2Fin.ext_sub hH.sub
  have hopen : IsOpen (H \ a.stem.finiteTrace) := QuantumZipper.isOpen_H.sdiff hcl
  have ha : ContinuousOn (fun v => a.θ * chi a.k - chi a.k * a.stem.hydroArg v) H :=
    continuousOn_const.sub (continuousOn_const.mul hH.lift.1.1)
  rw [← N42_1Fin.field_word hk.1 hv]
  refine N42_1Fin.map_eq_field (hcf.meas_pull ha) fun φ => ?_
  obtain ⟨g, hg, hr⟩ := hm
  have hgv : ∀ v ∈ H, g (hf a.stem v) = hvalue m (hf a.stem v) := fun v hv =>
    (N26_2.hvalue_eq hopen sdiff_subset hg hr (hsub ⟨v, hv, rfl⟩)).symm
  have e1 : ∀ ω : HField, cis (pullAdd hWin (hf a.stem) (fun v => a.θ * chi a.k - chi a.k * a.stem.hydroArg v) ω φ) =
      cis (∫ z, (a.θ * chi a.k - chi a.k * a.stem.hydroArg z) * φ z) * cis (ω (hcf.push φ)) := fun ω => by
    rw [hcf.pull ha, add_comm, N42_1Fin.cis_add]
  simp only [e1]
  rw [integral_const_mul, h1, N42_1Fin.charGaussian_eq, N42_1Fin.charGaussian_eq, ← mul_assoc, ← N42_1Fin.cis_add]
  have hcov : greenCov (H \ a.stem.finiteTrace) (hcf.push φ) (hcf.push φ) = gc H φ φ := by
    have h2 : greenCov (H \ a.stem.finiteTrace) (hcf.push φ) (hcf.push φ) = greenCov (hf a.stem '' H) (hcf.push φ) (hcf.push φ) :=
      InteractingSLE.LocalSets.zeroGFFTestCov_eq_of_isClopen hopen sdiff_subset (hcf.isOpen QuantumZipper.isOpen_H subset_rfl) hsub
        (by
          have h3 := N62_1Fin.isOpen_rest hcl
          exact (congrArg (fun S => IsOpen ((H \ a.stem.finiteTrace) \ S)) hi).mpr h3) _ (hcf.push_sub φ)
    rw [h2]; exact hcf.push_cov QuantumZipper.isOpen_H subset_rfl φ φ
  rw [hcov]
  have hgc : ContinuousOn (fun v => g (hf a.stem v)) H := fun v hv =>
    ((hg _ (hsub ⟨v, hv, rfl⟩)).1.continuousAt.comp (f := hf a.stem) (hcf.hol.differentiableAt
      (QuantumZipper.isOpen_H.mem_nhds hv)).continuousAt).continuousWithinAt
  have hmean : (∫ z, (a.θ * chi a.k - chi a.k * a.stem.hydroArg z) * φ z) + m (hcf.push φ) =
      ∫ z, (a.slitData.word a.k 0 0).mean a.k z * φ z := by
    rw [hr (hcf.push φ) ((hcf.push_sub φ).trans hsub), hcf.push_int,
      ← integral_add (N4_6FieldCompose.integrable_mul_test (U := hWin) ha φ) (N4_6FieldCompose.integrable_mul_test (U := hWin) hgc φ)]
    have h4 : EqOn ((a.slitData.word a.k 0 0).mean a.k)
        (fun v => (a.θ * chi a.k - chi a.k * a.stem.hydroArg v) + g (hf a.stem v)) H := fun v hv' => by
      rw [show (a.slitData.word a.k 0 0).mean a.k v = a.slitData.mean v from N42_1Fin.mean_word hk.1 hv hv', ← hc.mean v hv']
      show _ = _ + g (hf a.stem v)
      rw [hgv v hv', add_comm]
    rw [N37_3K0.integral_eq_of_eqOn h4]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show _ = _ * φ z
    ring
  rw [hmean]

/-- The event of a regular landing, from the ray. -/
def Hit (b : Steps) (z : ℂ) (γ : Ray) : Prop :=
  let c := Ray.limitPath hWin z γ
  (Ray.closedAt hWin z γ c ∧ c.openTrace ⊆ half ∧ c.finish = realPt (value c.finish).re) ∧ (value c.finish).re ∉ b.changes

theorem hit_iff (k θ : ℝ) (b : Steps) (z : ℂ) (h : HField) : (⟨k, θ, b, z, h⟩ : Arrival).regularHit ↔ Hit b z (halfRay k θ b z h) := Iff.rfl

/-- The seam, from the path. -/
def seamC (c : Curve) : ℝ := Classical.epsilon (SeamOf c (cornersC c).1 (cornersC c).2)

theorem seam_eq (a : Arrival) : a.seam = seamC a.stem := rfl

/-- **The field in the slit, given the record.** -/
theorem lawStep : LawStep := by
  classical
  intro k θ b z hk hk2 hb hz A P _
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hPr : IsProbabilityMeasure b.law := N43_2Fin.isProb_law hk hb
  have hR : Measurable (halfRay k θ b z) := (N43_2Fin.version (θ := θ) hk hb hz).1
  obtain ⟨M, hG, hH, hC⟩ := ae_core (θ := θ) hk hb hz
  set E : Set HField := {h | (A h).regularHit} with hE
  have hEm : NullMeasurableSet E b.law := null_hit hk hb hz
  refine ⟨hEm, ?_⟩
  have hcrv := ae_crv (θ := θ) hk hb hz
  have hrecm : AEMeasurable (fun h => (A h).record) P := aem_rec hk hk2 hb hz (m := fun h => hvalue (M h))
    ((ae_restrict_iff'₀ hEm).2 (by filter_upwards [hcrv, hC] with h h1 h2 h3 using ⟨h1, h2 h3⟩))
  have hunzm : AEMeasurable (fun h => (A h).unzipped) P := aem_unz hk hb hz
    ((ae_restrict_iff'₀ hEm).2 (by filter_upwards [hcrv, hC] with h h1 h2 h3 using ⟨h1, _, _, (h2 h3).hyd⟩))
  -- the ray in a standard space
  have hgood : ∀ᵐ h ∂b.law, ∀ n, halfRay k θ b z h n ∈ N22_1Fin.Good :=
    (N43_2Fin.ae_rg_half (θ := θ) hk hb hz).mono fun h hh n => (hh.adm n).good
  let d : HField → RayStd := fun h => encR (halfRay k θ b z h)
  have hd : Measurable d := measurable_encR.comp hR
  have hdR : ∀ᵐ h ∂b.law, halfRay k θ b z h = decR (d h) := hgood.mono fun h hh => (decR_encR hh).symm
  have hsig : readSigma b.law (halfRay k θ b z) = readSigma b.law d :=
    le_antisymm (readSigma_mono_of measurable_decR hdR) (readSigma_mono_of measurable_encR (ae_of_all _ fun _ => rfl))
  -- versions
  obtain ⟨G, hGm, hGe⟩ : ∃ G : HField → HField, Measurable G ∧ ∀ᵐ h ∂b.law, h ∈ E → (A h).unzipped = G h :=
    ⟨hunzm.mk _, hunzm.measurable_mk, (ae_restrict_iff'₀ hEm).1 hunzm.ae_eq_mk⟩
  let r₀ : Curve × ℤ × ℝ := (A 0).record
  let Y : HField → Curve × ℤ × ℝ := fun h => if h ∈ E then (A h).record else r₀
  have hYe : ∀ h ∈ E, Y h = (A h).record := fun h hh => ite_eq_left hh
  have hY : AEMeasurable Y b.law := by
    obtain ⟨E', e1, e2, e3⟩ := hEm.exists_measurable_superset_ae_eq
    refine ⟨fun h => if h ∈ E' then hrecm.mk _ h else r₀, Measurable.ite e2 hrecm.measurable_mk measurable_const, ?_⟩
    filter_upwards [(ae_restrict_iff'₀ hEm).1 hrecm.ae_eq_mk, e3] with h h1 h2
    have h3 : h ∈ E' ↔ h ∈ E := iff_of_eq h2
    by_cases hh : h ∈ E
    · rw [hYe h hh, h1 hh]; exact (ite_eq_left (h3.2 hh)).symm
    · rw [show Y h = r₀ from ite_eq_right hh]; exact (ite_eq_right fun h4 => hh (h3.1 h4)).symm
  -- the characters on the fibers
  have hchar : ∀ φ : HTest, (b.law)[fun h : HField => cis (h φ) | observed d] =ᵐ[b.law]
      fun h => charGaussian (M h φ) (greenCov (H \ (halfPath k θ b z h).finiteTrace) φ φ) := fun φ => by
    have h1 := hG.2.2 φ
    rw [hsig] at h1
    exact (condExp_readSigma hd (integrable_cis (P := b.law)
      (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable)).symm.trans h1
  have hall := N43_3Fin.Rst.all_tests hd (A := fun h => H \ (halfPath k θ b z h).finiteTrace)
    (ae_of_all _ fun h => ⟨N43_3Fin.Rst.isOpen_off _, sdiff_subset⟩) hchar
  have hconst : ∀ᵐ h₀ ∂b.law, ∀ᵐ h ∂fib b.law d h₀, halfRay k θ b z h = halfRay k θ b z h₀ := by
    filter_upwards [InteractingSLE.Exist.Staged.ae_ae_eq_of_comap (P := b.law) hd,
      CondKernelAe.ae_ae_condExpKernel (m := observed d) hdR, hdR] with h₀ a1 a2 a3
    filter_upwards [a1, a2] with h e1 e2
    rw [e2, e1, ← a3]
  have hidx : ∀ᵐ h ∂b.law, h ∈ E → (pas (A h)).terminalIndex (A h).x (A h).index ∧
      ∀ j, (pas (A h)).terminalIndex (A h).x j → (A h).index = j := by
    filter_upwards [ae_term (θ := θ) hk hb hz, N62_1Fin.jumps (θ := θ) hk hb hz, indexStep k θ b z hk hb hz] with h h1 h2 h3 hh
    exact ⟨h1 hh, fun j hj => h3 _ j (h2 hh).1 hj⟩
  -- a field with the same ray
  have hsame : ∀ h h₀, halfRay k θ b z h = halfRay k θ b z h₀ → (h ∈ E ↔ h₀ ∈ E) ∧ (A h).stem = (A h₀).stem := fun h h₀ e => by
    refine ⟨?_, ?_⟩
    · show Hit b z (halfRay k θ b z h) ↔ Hit b z (halfRay k θ b z h₀)
      rw [e]
    · show Ray.limitPath hWin z (halfRay k θ b z h) = Ray.limitPath hWin z (halfRay k θ b z h₀)
      rw [e]
  have hYc : ∀ᵐ h₀ ∂b.law, ∀ᵐ h ∂fib b.law d h₀, (h ∈ E ↔ h₀ ∈ E) ∧ Y h = Y h₀ := by
    filter_upwards [hconst, hidx, CondKernelAe.ae_ae_condExpKernel (m := observed d) hidx] with h₀ a1 a2 a3
    filter_upwards [a1, a3] with h e1 e2
    obtain ⟨c1, c2⟩ := hsame h h₀ e1
    refine ⟨c1, ?_⟩
    by_cases hh : h₀ ∈ E
    · rw [hYe _ hh, hYe _ (c1.2 hh)]
      have e3 : pas (A h) = pas (A h₀) := by
        show Passage.ray hWin z (halfRay k θ b z h) k θ = Passage.ray hWin z (halfRay k θ b z h₀) k θ
        rw [e1]
      have e4 : (A h).x = (A h₀).x := by
        show (value (A h).stem.finish).re = (value (A h₀).stem.finish).re
        rw [c2]
      have e5 : (A h).index = (A h₀).index := (e2 (c1.2 hh)).2 _ (by rw [e3, e4]; exact (a2 hh).1)
      show ((A h).stem, (A h).index, (A h).seam) = ((A h₀).stem, (A h₀).index, (A h₀).seam)
      rw [seam_eq, seam_eq, c2, e5]
    · rw [show Y h = r₀ from ite_eq_right fun h2 => hh (c1.1 h2), show Y h₀ = r₀ from ite_eq_right hh]
  have hfib : ∀ᵐ h₀ ∂b.law, h₀ ∈ E → (fib b.law d h₀).map G = (slitC k θ b (Y h₀)).law := by
    filter_upwards [hall, hconst, hC, hH, CondKernelAe.ae_ae_condExpKernel (m := observed d) hGe,
      CondKernelAe.ae_ae_condExpKernel (m := observed d) hC] with h₀ a1 a2 a3 a4 a5 a6 hE0
    have h1 := fiber_law (κ := fib b.law d h₀) (a := A h₀) hk hb (a3 hE0) a1 a4
    rw [hYe _ hE0]
    refine Eq.trans (Measure.map_congr ?_) h1
    filter_upwards [a2, a5, a6] with h e1 e2 e3
    obtain ⟨c1, c2⟩ := hsame h h₀ e1
    rw [← e2 (c1.2 hE0), unz_eq (e3 (c1.2 hE0)).hyd]
    show pullAdd hWin (hf (A h).stem) (fun w => θ * chi k - chi k * (A h).stem.hydroArg w) h = _
    rw [c2]
  -- the kernel
  let κ : Kernel RayStd HField := (condDistrib (id : HField → HField) d b.law).map G
  have hκ : ∀ᵐ h ∂b.law, κ (d h) = (fib b.law d h).map G := by
    filter_upwards [N21_1Pair.condDistrib_id_eq_condExpKernel (P := b.law) hd] with h e
    exact (Kernel.map_apply _ hGm _).trans (congrArg (Measure.map G) e)
  obtain ⟨L, hLm, hLp, hLe⟩ := ker_meas (P := P) (Y := Y) (L := fun r => (slitC k θ b r).law) hY.restrict (κ := fun h => κ (d h))
    (κ.measurable.comp hd) ((ae_restrict_iff'₀ hEm).2 (by
      filter_upwards [hκ, hfib] with h e1 e2 hh
      refine ⟨?_, e1.trans (e2 hh)⟩
      rw [e1]
      exact (Measure.isProbabilityMeasure_map_iff hGm.aemeasurable).2 inferInstance))
  have hLe' : ∀ᵐ h ∂b.law, h ∈ E → (slitC k θ b (Y h)).law = L (Y h) := (ae_restrict_iff'₀ hEm).1 (ae_of_ae_map hY.restrict hLe)
  have key : Given P Y G L := by
    refine given_of_fibers (d := d) hEm hY hGm.aemeasurable hLm.aemeasurable hLp ?_
    filter_upwards [hYc, hfib, hLe'] with h₀ a1 a2 a3
    exact ⟨a1, fun hh => (a2 hh).trans (a3 hh)⟩
  exact RMk.given_congr (N9_4Fin.given_congr key (hLe.mono fun _ h => h.symm))
    ((ae_restrict_iff'₀ hEm).2 (ae_of_all _ hYe)) ((ae_restrict_iff'₀ hEm).2 (hGe.mono fun h e hh => (e hh).symm))

end IGBlueprint.Lib.N62_5Fin
