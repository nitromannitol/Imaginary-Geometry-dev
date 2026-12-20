import IGBlueprint.Lib.N1_1Adapt
import IGBlueprint.Lib.N1_1SStop

/-! Capacity levels as prefix stops on driven curves. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff
open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal
  IGBlueprint.Lib.N4_3Rep
local notation "I" => unitInterval

theorem capU_of_part {c d : Curve} (hc : GoodD c) (hd : GoodD d)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (he : c.part 0 s = d.part 0 t) :
    capU c s = capU d t := by
  rcases hs.2.eq_or_lt with h|h
  · rcases ht.2.eq_or_lt with h'|h'
    · simp [capU,h,h']
    · rw [h] at he
      exact (not_part_one_eq hc.1 hd.1 ht h' he).elim
  rcases ht.2.eq_or_lt with h'|h'
  · rw [h'] at he
    exact (not_part_one_eq hd.1 hc.1 hs h he.symm).elim
  simp only [capU,h,h',↓reduceIte,capClock_of_part hs h ht h' he]

theorem capU_left {c : Curve} (hg : GoodD c) {u : ℝ} (hu : u ∈ I) (hu0 : 0 < u) :
    capU c u ≤ ⨆ w ∈ Ico (0 : ℝ) u, capU c w := by
  by_contra! h
  obtain ⟨t,ht,hle,ht'⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  obtain ⟨n,hn⟩ := exists_capU_gt hg hu hu0 ht ht'
  have hmem : u * (1 - 1 / ((n : ℝ) + 1)) ∈ Ico (0 : ℝ) u := by
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    exact ⟨mul_nonneg hu.1 (by linarith),by nlinarith⟩
  exact (hle.trans hn).not_ge (le_iSup₂_of_le _ hmem le_rfl)

theorem exists_cap_cut {E : Set Curve} (hE : MeasurableSet E) (hg : ∀ c ∈ E, GoodD c) :
    ∃ Ψ : ℚ → Curve → ℝ≥0∞, (∀ ℓ, (passStop (envL Ψ) ℓ).Valid) ∧
      ∀ c ∈ E, ∀ v ∈ I, envL Ψ (c.part 0 v) = capU c v := by
  have hm (r : ℚ) : Measurable (E.indicator fun c => capU c (r / Lc c)) := by
    refine measurable_of_restrict_of_restrict_compl hE ?_ ?_
    · let a (c : E) := (r : ℝ) / Lc c.1
      have ha : Measurable a := (measurable_Lc.comp measurable_subtype_coe).const_div _
      have h := measurable_capClock_at (E := E) (fun c hc => (hg c hc).2.1)
        (ha.div (ha.const_sub 1))
      have h' : Measurable fun c : E => capU c.1 (a c) :=
        Measurable.ite (measurableSet_lt ha measurable_const)
          (ENNReal.measurable_ofReal.comp h) measurable_const
      convert h' using 1
      funext c
      exact indicator_of_mem c.2 _
    · have he : (Eᶜ).domRestrict (E.indicator fun c => capU c (r / Lc c)) = fun _ => 0 := by
        funext c
        exact indicator_of_notMem c.2 _
      rw [he]
      exact measurable_const
  obtain ⟨Ψ,hΨm,hΨ⟩ := exists_prefix_clock_on (F := capU) hE hm
    (fun _ hr c hc d hd hrc hrd he => capU_of_part (hg c hc) (hg d hd)
      ⟨div_nonneg hr (Lc_nonneg c),(div_le_one (hg c hc).1.Lc_pos).2 hrc⟩
      ⟨div_nonneg hr (Lc_nonneg d),(div_le_one (hg d hd).1.Lc_pos).2 hrd⟩ he)
  exact ⟨Ψ,passStop_envL_valid hΨm,fun c hc _ hv => envL_part_of (hg c hc).1.Lc_pos
    (hΨ c hc) (capU_mono (hg c hc).2.1) (fun _ hu hu0 => capU_left (hg c hc) hu hu0) hv⟩

variable {E : Set Curve} {Φ : Curve → ℝ≥0∞}

theorem capacity_pass (hg : ∀ c ∈ E, GoodD c)
    (he : ∀ c ∈ E, ∀ v ∈ I, Φ (c.part 0 v) = capU c v)
    {c : Curve} (hc : c ∈ E) (t : ℝ≥0) :
    let τ := passT Φ t c
    τ < 1 ∧ capClock (cf c) (τ / (1-τ)) = t ∧ c ∈ (passStop Φ t).live := by
  obtain ⟨hgood,hd,hL⟩ := hg c hc
  let A := capInv (cf c) t
  have hl : ENNReal.ofReal t < capLife (cf c) := by rw [hL]; exact ENNReal.ofReal_lt_top
  obtain ⟨ha,hA⟩ := hd.capInv_spec t.coe_nonneg hl
  let u := A / (1 + A)
  have hu : u ∈ Ico (0 : ℝ) 1 := stretch_mem ha
  have hu' : u ∈ I := ⟨hu.1,hu.2.le⟩
  have hback : u / (1 - u) = A := by
    have hpos : 0 < 1 + A := by dsimp [A]; linarith
    rw [div_eq_iff (sub_pos.mpr hu.2).ne']
    dsimp [u]
    field_simp
    ring
  have hcap : Φ (c.part 0 u) = t := by
    rw [he c hc u hu',capU,ite_eq_left hu.2,hback]
    exact (congrArg ENNReal.ofReal hA).trans ENNReal.ofReal_coe_nnreal
  have hτ : passT Φ t c = u := by
    refine le_antisymm (passT_le hu' hcap.ge) (le_csInf (insert_nonempty _ _) ?_)
    rintro v (rfl | hv)
    · exact hu.2.le
    obtain ⟨hv,hv'⟩ := hv
    rcases hv.2.eq_or_lt with h|h
    · exact hu.2.le.trans_eq h.symm
    have hv0 : 0 ≤ v / (1-v) := div_nonneg hv.1 (sub_pos.mpr h).le
    rw [he c hc v hv,capU,ite_eq_left h,← ENNReal.ofReal_coe_nnreal] at hv'
    have hle := (ENNReal.ofReal_le_ofReal_iff (hd.capClock_nonneg hv0)).mp hv'
    exact (stretch_le_iff ha h).mpr (hd.strictMonoOn_capClock.le_iff_le ha hv0 |>.mp
      (hA.le.trans hle))
  dsimp only
  rw [hτ,hback]
  refine ⟨hu.2,hA,?_,?_⟩
  · change (t : ℝ≥0∞) ≤ Φ (c.part 0 (passT Φ t c))
    rw [hτ,hcap]
  · intro h
    have hh : c.part 0 (passT Φ t c) = c := h
    rw [hτ] at hh
    exact not_part_one_eq hgood hgood hu' hu.2 ((part_zero_one c).trans hh.symm)

theorem capacity_cutAt (hg : ∀ c ∈ E, GoodD c)
    (he : ∀ c ∈ E, ∀ v ∈ I, Φ (c.part 0 v) = capU c v)
    {t : ℝ≥0} (ht : 0 < t) : CutAt (passStop Φ t) E := by
  intro c hc _
  obtain ⟨hu,hv,-⟩ := capacity_pass hg he hc t
  have h0 : 0 < passT Φ t c := by
    refine lt_of_le_of_ne (passT_mem c).1 fun h => ?_
    rw [← h,zero_div,(hg c hc).2.1.capClock_zero] at hv
    exact (NNReal.coe_pos.mpr ht).ne hv
  refine ⟨_,⟨h0,hu⟩,passStop_cut c,(hg c hc).1.Lc_pos,?_⟩
  rw [show c.run 1 = pole from (hg c hc).1.1.2.1]
  exact run_ne_pole_of (hg c hc).1.2.2 ⟨h0.le,hu⟩

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

theorem drive_at_capacity (hg : ∀ c ∈ E, GoodD c)
    (he : ∀ c ∈ E, ∀ v ∈ I, Φ (c.part 0 v) = capU c v)
    {c d : Curve} (hc : c ∈ E) (hd : d ∈ E) (t : ℝ≥0) (x : ℝ)
    (h : (passStop Φ t).cut c = (passStop Φ t).cut d) :
    WE E c t = WE E d t ∧ VE E x c t = VE E x d t := by
  rcases (show 0 ≤ t from bot_le).eq_or_lt with h0|ht
  · subst t
    exact drive_eq_zero hc hd (hg _ hc) (hg _ hd)
  obtain ⟨hs,hT,-⟩ := capacity_pass hg he hc t
  obtain ⟨hr,-⟩ := capacity_pass hg he hd t
  rw [passStop_cut,passStop_cut] at h
  let K := {s : ℝ≥0 | WE E c s = WE E d s} ∩ {s : ℝ≥0 | VE E x c s = VE E x d s}
  have hK : IsClosed K := (isClosed_eq (continuous_WE _ _) (continuous_WE _ _)).inter
    (isClosed_eq (continuous_VE _ _ _) (continuous_VE _ _ _))
  have hlt : Iio t ⊆ K := by
    intro s hs'
    have ht' := (NNReal.coe_lt_coe.mpr (mem_Iio.mp hs')).trans_eq hT.symm
    exact ⟨WE_eq_of_part hc hd (hg _ hc) (hg _ hd) (passT_mem c) hs (passT_mem d) hr h ht',
      VE_eq_of_part hc hd (hg _ hc) (hg _ hd) (passT_mem c) hs (passT_mem d) hr h x ht'⟩
  exact closure_minimal hlt hK (show t ∈ closure (Iio t) by
    rw [closure_Iio' (show (Iio t).Nonempty from ⟨0,ht⟩)]; exact mem_Iic.mpr (le_refl t))

theorem capacity_observations {μ : Measure Curve} (hE : MeasurableSet E)
    (ha : ∀ᵐ c ∂μ, c ∈ E) (hg : ∀ c ∈ E, GoodD c)
    (he : ∀ c ∈ E, ∀ v ∈ I, Φ (c.part 0 v) = capU c v)
    (hmono : ∀ c : Curve, MonotoneOn (fun u => Φ (c.part 0 u)) I)
    (hcm : ∀ ℓ, Measurable (passStop Φ ℓ).cut) (x : ℝ) :
    let F := cutFilt μ Φ hmono hcm
    MeasurableSet[F 0] E ∧ Adapted F (fun t c => WE E c t) ∧
      Adapted F (fun t c => VE E x c t) := by
  have hm (t : ℝ≥0) {f : Curve → ℝ} (hf : Measurable f)
      (hfac : ∀ c ∈ E, ∀ d ∈ E, (passStop Φ t).cut c = (passStop Φ t).cut d → f c = f d) :
      Measurable[cutFilt μ Φ hmono hcm t] f := by
    obtain ⟨g,hg',he'⟩ := exists_measurable_factor_real (hcm t) hf hE hfac
    refine (measurable_cutFilt_iff μ hmono hcm t).mpr ⟨hf,fun A hA => ⟨g ⁻¹' A,hg' hA,?_⟩⟩
    filter_upwards [ha] with c hc
    show (f c ∈ A) = (g ((passStop Φ t).cut c) ∈ A)
    rw [he' c hc]
  have hD := fun c hc => (hg c hc).2.1
  refine ⟨MeasurableSpace.measurableSet_inf.mpr ⟨hE,univ,MeasurableSet.univ,?_⟩,
    fun t => hm t (measurable_WE_at hE hD t) (fun c hc d hd h =>
      (drive_at_capacity hg he hc hd t x h).1),
    fun t => hm t (measurable_VE_at hE hD x t) (fun c hc d hd h =>
      (drive_at_capacity hg he hc hd t x h).2)⟩
  filter_upwards [ha] with c hc
  exact propext (iff_of_true hc (mem_univ _))

end IGBlueprint.Lib.N1_1.GapCutoff
