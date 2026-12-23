import IGBlueprint.Lib.N29_8Geo
import IGBlueprint.Lib.N27_1FinRdA
import IGBlueprint.Lib.N28_1FinStop
import IGBlueprint.Lib.N42_1FinRead

/-!
# Node 29.8, one fibre: the observation of the second ray

`cod`: the code of the second ray stopped at `t`. `tip_known`: it knows the lifted tip at the time `t`.
`fib_obs`: the stretch of the second ray in a lens is observed along the past of the ray.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N29_8Fib
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_8Geo
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath rayDecode_good measurable_rayDecode measurable_rayCode
  rayDecode_rayCode good_absolute Good SamePast)

theorem good_fine {e : PlaneRay} (h : Fine e) : e ∈ Good :=
  ⟨N28_1Fin.continuous_U h.gen, N28_1Fin.continuous_eta h.good, N28_1Fin.continuous_X h.good⟩

theorem tipped_absolute {e : PlaneRay} (h : Fine e) (t : ℝ) : N27_1Fin.Tipped t (e.absolute t) := by
  have h1 := (SamePast.absolute e t).geometricTo (h.gen t)
  exact ⟨good_absolute (good_fine h) t, h1.1, (h1.2.2.2 t le_rfl).2.1⟩

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {κ : Measure Ω} {b : Ω → PlaneRay}

/-- The code of the second ray stopped at `t`. -/
def cod (b : Ω → PlaneRay) (t : ℝ) (x : Ω) : RayPath := rayCode ((b x).absolute t)

omit mΩ in
theorem decode_cod (hf : ∀ x, Fine (b x)) (t : ℝ) (x : Ω) : rayDecode (cod b t x) = (b x).absolute t :=
  rayDecode_rayCode (good_absolute (good_fine (hf x)) t)

/-- Stopping a code. -/
def cut (s : ℝ) (c : RayPath) : RayPath := rayCode ((rayDecode c).absolute s)

theorem cut_meas (s : ℝ) : Measurable (cut s) :=
  measurable_rayCode.comp ((N22_1Fin.measurable_absolute s).comp
    (measurable_rayDecode.subtype_mk (h := rayDecode_good)))

omit mΩ in
theorem cut_cod (hf : ∀ x, Fine (b x)) {s t : ℝ} (hst : s ≤ t) (x : Ω) : cut s (cod b t x) = cod b s x := by
  unfold cut
  rw [decode_cod hf, N22_1Fin.absolute_absolute _ hst]; rfl

theorem cod_meas (hb : Measurable b) (hf : ∀ x, Fine (b x)) (t : ℝ) : Measurable (cod b t) :=
  measurable_rayCode.comp ((N22_1Fin.measurable_absolute t).comp (hb.subtype_mk (h := fun x => good_fine (hf x))))

theorem cod_mono (hf : ∀ x, Fine (b x)) {s t : ℝ} (hst : s ≤ t) : readSigma κ (cod b s) ≤ readSigma κ (cod b t) :=
  N42_1Fin.readSigma_mono_of (cut_meas s) (ae_of_all _ fun x => (cut_cod hf hst x).symm)

/-- **The lifted tip is known.** -/
theorem tip_known (hb : Measurable b) (hf : ∀ x, Fine (b x)) (t : ℝ) :
    Measurable[readSigma κ (cod b t)] fun x => (b x).tipLog t := by
  obtain ⟨M, hM, h⟩ := N27_1Fin.exists_tip_read t
  have h1 : ∀ x, (b x).tipLog t = M (rayDecode (cod b t x)) := fun x => by
    have h2 : ((b x).absolute t).η t ≠ 0 := by
      show (b x).η (min t t) ≠ 0
      exact (hf x).ne _
    rw [decode_cod hf, h _ (tipped_absolute (hf x) t) h2, N29_1.tipLog_absolute le_rfl]
  refine N42_1Fin.measurable_readSigma_of (hM.comp measurable_rayDecode) ?_ (ae_of_all _ h1)
  have h3 : (fun x => (b x).tipLog t) = fun x => M (rayDecode (cod b t x)) := funext h1
  rw [h3]
  exact (hM.comp measurable_rayDecode).comp (cod_meas hb hf t)

theorem meas_dom : MeasurableSet (closure H \ {(0 : ℂ)}) := isClosed_closure.measurableSet.diff (measurableSet_singleton _)

variable {p : Seed} {φ : ℝ} {l : Lens}

/-- **The stretch of the second ray in a lens is observed.** -/
theorem fib_obs [Nonempty Ω] (hb : Measurable b)
    (hR : ∀ x, N29_8Geo.Runs p φ (b x) l (timesIn l (b x)) (posIn l (b x))) :
    Obs κ (fun t : ℚ => readSigma κ (cod b t)) (fun x => timesIn l (b x)) fun x => posIn l (b x) := by
  classical
  have hf : ∀ x, Fine (b x) := fun x => (hR x).cross.fine
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  have hc := (hR x₀).cross.cont
  have hi := (hR x₀).cross.injL
  have himg : ∀ B : Set ℂ, MeasurableSet B → MeasurableSet (l.liftMap '' ((closure H \ {0}) ∩ B)) := fun B hB =>
    (meas_dom.inter hB).image_of_continuousOn_injOn (hc.mono inter_subset_left) (hi.mono inter_subset_left)
  have hmem : ∀ t : ℚ, MeasurableSet[readSigma κ (cod b t)] {x | (t : ℝ) ∈ timesIn l (b x)} := fun t => by
    have h1 := himg univ MeasurableSet.univ
    rw [inter_univ] at h1
    exact tip_known hb hf t h1
  refine ⟨fun t => N42_1Fin.readSigma_le _, fun s t hst => cod_mono hf (by exact_mod_cast hst),
    fun t s hs h0 => N42_1Fin.readSigma_null s hs h0, fun x => (hR x).run, hmem, fun t B hB => ?_⟩
  have e : ({x | (t : ℝ) ∈ timesIn l (b x)}.indicator fun x => posIn l (b x) t) ⁻¹' B =
      ((fun x => (b x).tipLog t) ⁻¹' (l.liftMap '' ((closure H \ {0}) ∩ B))) ∪
        ({x | (t : ℝ) ∈ timesIn l (b x)}ᶜ ∩ {_x | (0 : ℂ) ∈ B}) := by
    ext x
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    by_cases ht : (t : ℝ) ∈ timesIn l (b x)
    · rw [indicator_of_mem (show x ∈ {x | (t : ℝ) ∈ timesIn l (b x)} from ht)]
      obtain ⟨h1, h2⟩ := Trip.pos_spec ht
      constructor
      · exact fun h => Or.inl ⟨_, ⟨h1, h⟩, h2⟩
      · rintro (⟨z, ⟨h3, h4⟩, h5⟩ | ⟨h3, -⟩)
        · rwa [show posIn l (b x) t = z from hi h1 h3 (h2.trans h5.symm)]
        · exact absurd ht h3
    · rw [indicator_of_notMem (show x ∉ {x | (t : ℝ) ∈ timesIn l (b x)} from ht)]
      constructor
      · exact fun h => Or.inr ⟨ht, h⟩
      · rintro (⟨z, ⟨h3, -⟩, h5⟩ | ⟨-, h3⟩)
        · exact absurd ⟨z, h3, h5⟩ ht
        · exact h3
  rw [e]
  exact @MeasurableSet.union _ (readSigma κ (cod b t)) _ _ (tip_known hb hf t (himg B hB))
    (@MeasurableSet.inter _ (readSigma κ (cod b t)) _ _ (@MeasurableSet.compl _ _ (readSigma κ (cod b t)) (hmem t))
      (@MeasurableSet.const _ (readSigma κ (cod b t)) _))

omit mΩ in
/-- The half paths have drivers. -/
theorem fib_driver (hR : ∀ x, N29_8Geo.Runs p φ (b x) l (timesIn l (b x)) (posIn l (b x))) : ∃ W : Ω → ℝ≥0 → ℝ,
    ∀ x, (pth (fun x => timesIn l (b x)) (fun x => posIn l (b x)) x).driven (W x) := by
  choose W hW using fun x => ((n29_3 _ (run_valid (hR x).run)).2.2.2.2.2.2.2 (run_inj (hR x).run)).2
  exact ⟨W, hW⟩

end IGBlueprint.Lib.N29_8Fib
