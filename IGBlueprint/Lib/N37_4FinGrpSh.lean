import IGBlueprint.Lib.N22_1Local
import IGBlueprint.Lib.N22_1FinInv
import IGBlueprint.Lib.N29_7FinFil
import IGBlueprint.Lib.N28_4FinCanon

/-!
# Node 37.4, `LocalStep`: a shift of the plane field off the past does not change the past

`plane_shift`: let `F` read the ray of the plane from the field modulo `r`. Almost surely, at every time `T` at which the support of
the smooth function `θ` misses the past of the ray, the ray of the field shifted by `θ` has the same past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

/-- The set `K` is off the past at the rational time `q`, read at rational times. -/
def Far (K : Set ℂ) (η : ℝ → ℂ) (q : ℚ) : Prop :=
  (0 : ℂ) ∉ K ∧ ∃ n : ℕ, ∀ s : ℚ, s ≤ q → η (s : ℝ) ∉ Metric.thickening (1 / (n + 1 : ℝ)) K

theorem far_iff {K : Set ℂ} (hK : IsCompact K) {e : PlaneRay} (hc : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0)) (q : ℚ) :
    Far K e.η q ↔ K ⊆ e.outside q := by
  constructor
  · rintro ⟨h1, n, hn⟩ x hx (rfl | ⟨t, ht, rfl⟩)
    · exact h1 hx
    have hn0 : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have h2 : e.η ⁻¹' Metric.thickening (1 / (n + 1 : ℝ)) K ∈ 𝓝 t :=
      hc.continuousAt.preimage_mem_nhds (Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hn0 _ hx))
    obtain ⟨l, u, ⟨hl, hu⟩, h3⟩ := mem_nhds_iff_exists_Ioo_subset.1 h2
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hl
    exact hn s (by exact_mod_cast (hs2.le.trans ht : (s : ℝ) ≤ q)) (h3 ⟨hs1, hs2.trans hu⟩)
  · intro h
    refine ⟨fun h1 => h h1 (Or.inl rfl), ?_⟩
    obtain ⟨δ, hδ, hd⟩ := (disjoint_left.2 h : Disjoint K (e.trace q)).exists_thickenings hK
      (N21_3.isClosed_trace e q h0 hc.continuousOn)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    refine ⟨n, fun s hs h1 => ?_⟩
    have hs' : (s : ℝ) ≤ q := by exact_mod_cast hs
    exact disjoint_left.1 hd (Metric.thickening_mono hn.le K h1) (Metric.self_subset_thickening hδ _ (Or.inr ⟨s, hs', rfl⟩))

/-- `K` is off the past at `q`, and the ray is in `B` at the time `s` stopped at `q`. -/
def Evt (K : Set ℂ) (q s : ℚ) (B : Set ℂ) : Set PlaneRay := {e | Far K e.η q ∧ e.η (min (s : ℝ) q) ∈ B}

theorem measurableSet_far (K : Set ℂ) (q : ℚ) {X : Type*} [MeasurableSpace X] {f : X → ℝ → ℂ} (hf : ∀ t, Measurable fun x => f x t) :
    MeasurableSet {x | Far K (f x) q} := by
  have h1 : {x | Far K (f x) q} = {_x : X | (0 : ℂ) ∉ K} ∩ ⋃ n : ℕ, ⋂ s : ℚ, ⋂ _ : s ≤ q,
      ((fun x => f x s) ⁻¹' Metric.thickening (1 / (n + 1 : ℝ)) K)ᶜ := by
    ext x; simp [Far]
  rw [h1]
  exact (MeasurableSet.const _).inter (MeasurableSet.iUnion fun n => MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ =>
    ((hf s) Metric.isOpen_thickening.measurableSet).compl)

theorem measurableSet_evt (K : Set ℂ) (q s : ℚ) {B : Set ℂ} (hB : MeasurableSet B) : MeasurableSet (Evt K q s B) :=
  (measurableSet_far K q fun t => N21_2Fin.measurable_rayη t).inter ((N21_2Fin.measurable_rayη _) hB)

variable {p : Seed} {F : WPField p.r → PlaneRay}

theorem evt_past (K : Set ℂ) (q s : ℚ) {B : Set ℂ} (hB : MeasurableSet B) :
    MeasurableSet[Fst (entrance p) fun _ => (q : ℝ)] {x : PlanePair p | x.1 ∈ Evt K q s B} := by
  refine mem_readSigma.2 ⟨measurable_fst (measurableSet_evt K q s hB),
    {z | Far K (fun t => (z.2.1 t).2.2) q ∧ (z.2.1 (min (s : ℝ) q)).2.2 ∈ B}, ?_, ae_of_all _ fun x => ?_⟩
  · have hm : ∀ t : ℝ, Measurable fun z : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord => (z.2.1 t).2.2 := fun t =>
      measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)))
    exact (measurableSet_far K q hm).inter (hm _ hB)
  · have h1 : ∀ t : ℝ, (((hist (p := p) (fun _ => (q : ℝ)) x).2.1 t).2.2 : ℂ) = x.1.η (min t q) := fun _ => rfl
    show Far K x.1.η q ∧ _ ↔ Far K _ q ∧ _ ∈ B
    simp only [h1, min_assoc, min_self]
    refine and_congr_left fun _ => and_congr_right fun _ => exists_congr fun n => forall_congr' fun s => forall_congr' fun hs => ?_
    show _ ↔ x.1.η (min (s : ℝ) q) ∉ _
    rw [min_eq_left (by exact_mod_cast hs : (s : ℝ) ≤ q)]

theorem recordStop_real (P : Measure PlaneRay) (t : ℝ) : RecordStop P PlaneRay.past fun _ => t :=
  ⟨aemeasurable_const, fun s => by
    by_cases h : t ≤ s
    · exact ⟨univ, @MeasurableSet.univ _ (observed fun r : PlaneRay => r.past s), Eventually.of_forall fun r => by simp [h]⟩
    · exact ⟨∅, @MeasurableSet.empty _ (observed fun r : PlaneRay => r.past s), Eventually.of_forall fun r => by simp [h]⟩⟩

/-- **An event of the past at which the support is off the past is not changed by the shift.** -/
theorem evt_shift (hp : p.good) (hk : p.q < 4) (hF : PlaneVersion p F) (θ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) (q s : ℚ) {B : Set ℂ}
    (hB : MeasurableSet B) : ∀ᵐ y ∂wpField p.r,
      F (slide (dirFld ⊤ θ 1) y) ∈ Evt (tsupport θ.1) q s B ↔ F y ∈ Evt (tsupport θ.1) q s B := by
  classical
  have hJ := (isEntrance hp).2.1
  have := hJ.1
  have hr := r_pos hp
  have hsnd := entrance_snd hp
  set S : Set PlaneRay := Evt (tsupport θ.1) q s B with hSdef
  have hS : MeasurableSet S := measurableSet_evt _ q s hB
  let w : PlanePair p → ℂ := {x : PlanePair p | x.1 ∈ S}.indicator fun _ => 1
  let b : WPField p.r → ℂ := (F ⁻¹' S).indicator fun _ => 1
  have hb : Measurable b := measurable_const.indicator (hF.1 hS)
  have hwb : ∀ᵐ x ∂entrance p, b x.2 = w x := by
    filter_upwards [hF.2] with x hx
    show (F ⁻¹' S).indicator (fun _ => (1 : ℂ)) x.2 = {x : PlanePair p | x.1 ∈ S}.indicator (fun _ => 1) x
    unfold indicator
    refine if_congr ?_ rfl rfl
    show F x.2 ∈ S ↔ x.1 ∈ S
    rw [hx]
  have hw : AEStronglyMeasurable[Fst (entrance p) fun _ => (q : ℝ)] w (entrance p) :=
    ((stronglyMeasurable_const (b := (1 : ℂ))).indicator (evt_past _ q s hB)).aestronglyMeasurable
  have hwC : ∀ᵐ x ∂entrance p, ‖w x‖ ≤ 1 := ae_of_all _ fun x => by
    show ‖indicator _ _ _‖ ≤ 1
    unfold indicator; split_ifs <;> simp
  have hbC : ∀ h, ‖b h‖ ≤ 1 := fun h => by
    show ‖indicator _ _ _‖ ≤ 1
    unfold indicator; split_ifs <;> simp
  obtain ⟨M, n, hM⟩ := exists_stopData hJ (recordStop_real ((entrance p).map Prod.fst) q)
  have hint : ∀ φ : TestC, resonant p.r φ → ∫ h, h.character φ * b h ∂wpField p.r = ∫ x, x.2.character φ * w x ∂entrance p :=
    fun φ hφ => by
      have hm := N21_2Fin.measurable_character (V := ⊤) hr hφ
      rw [← hsnd, integral_map measurable_snd.aemeasurable (f := fun h : WPField p.r => h.character φ * b h)
        (hm.mul hb).aestronglyMeasurable]
      exact integral_congr_ae (hwb.mono fun x hx => by simp only [hx])
  have hdir : DirInv (wpField p.r) b θ := fun t χ hχ => by
    rw [hint _ hχ, hint _ (resonant_add hχ (resonant_of_mass (by rw [mass_smul', mass_lapT, mul_zero])))]
    refine green_dir hp hJ hM hw hwC θ ?_ t hχ
    filter_upwards [N29_7Fin.ae_ray_entrance hp hk] with x hx h0
    have h1 : x.1 ∈ S := by
      by_contra h
      exact h0 (indicator_of_notMem (show x ∉ {x : PlanePair p | x.1 ∈ S} from h) _)
    exact (far_iff θ.2.2.1.isCompact hx.1.full.st.1.2.1 (N22_1Fin.Starts.tendsto hx.1.full.st) q).1 h1.1
  have hfin := shift_invariant hr θ hb hbC hdir 1
  filter_upwards [hfin] with y hy
  have h1 : ∀ z, b z = 1 ↔ F z ∈ S := fun z => by
    show indicator _ _ _ = _ ↔ _
    unfold indicator
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun h' => absurd h' zero_ne_one, fun h' => absurd h' h⟩
  rw [← h1, ← h1, hy]

theorem outside_anti (e : PlaneRay) {s t : ℝ} (h : s ≤ t) : e.outside t ⊆ e.outside s :=
  compl_subset_compl.2 (insert_subset_insert (image_mono (Iic_subset_Iic.2 h)))

/-- Two rays with the same events agree as long as the set is off the past. -/
theorem same_of_evt {K : Set ℂ} (hK : IsCompact K) {e e' : PlaneRay} (hc : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0))
    (hc' : Continuous e'.η) (h : ∀ q s : ℚ, ∀ B ∈ countableBasis ℂ, e ∈ Evt K q s B → e' ∈ Evt K q s B) {T : ℝ}
    (hT : K ⊆ e.outside T) : ∀ t ≤ T, e'.η t = e.η t := by
  have h1 : ∀ s : ℚ, (s : ℝ) < T → e'.η s = e.η s := fun s hs => by
    have h2 : Far K e.η s := (far_iff hK hc h0 s).2 (hT.trans (outside_anti e hs.le))
    by_contra hne
    obtain ⟨V, W, hV, hW, hxV, hyW, hd⟩ := t2_separation hne
    obtain ⟨B, hB, hyB, hBW⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open hyW hW
    have h3 := (h s s B hB ⟨h2, by rw [min_self]; exact hyB⟩).2
    rw [min_self] at h3
    exact disjoint_left.1 hd hxV (hBW h3)
  have h2 : IsClosed {t | e'.η t = e.η t} := isClosed_eq hc' hc
  intro t ht
  have h3 : t ∈ closure (((↑) : ℚ → ℝ) '' {s | (s : ℝ) < T}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨s, h4, h5⟩ := exists_rat_btwn (show t - ε < t by linarith)
    exact ⟨s, ⟨s, h5.trans_le ht, rfl⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
  exact closure_minimal (by rintro _ ⟨s, hs, rfl⟩; exact h1 s hs) h2 h3

/-- **A shift off the past does not change the past**, for the ray read from the field modulo `r`. -/
theorem plane_shift (hp : p.good) (hk : p.q < 4) (hF : PlaneVersion p F) (θ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) :
    ∀ᵐ y ∂wpField p.r, N28_4Fin.Nice (F y) ∧ N28_4Fin.Nice (F (slide (dirFld ⊤ θ 1) y)) ∧ ∀ T,
      (tsupport θ.1 ⊆ (F y).outside T ∨ tsupport θ.1 ⊆ (F (slide (dirFld ⊤ θ 1) y)).outside T) →
        ∀ t ≤ T, (F (slide (dirFld ⊤ θ 1) y)).η t = (F y).η t := by
  have hr := r_pos hp
  have hn : ∀ᵐ y ∂wpField p.r, N28_4Fin.Nice (F y) := by
    have h1 := N29_7Fin.ae_ray_entrance hp hk
    rw [← N28_4Fin.graph_entrance hp hF] at h1
    exact (ae_of_ae_map (hF.1.prodMk measurable_id).aemeasurable h1).mono fun y hy => hy.1
  have hac : (wpField p.r).map (slide (dirFld ⊤ θ 1)) ≪ wpField p.r := by
    rw [map_slide hr θ 1]; exact withDensity_absolutelyContinuous _ _
  have hn' := ae_of_ae_map (measurable_slide hr _).aemeasurable (hac.ae_le hn)
  have he : ∀ᵐ y ∂wpField p.r, ∀ q s : ℚ, ∀ B ∈ countableBasis ℂ,
      (F (slide (dirFld ⊤ θ 1) y) ∈ Evt (tsupport θ.1) q s B ↔ F y ∈ Evt (tsupport θ.1) q s B) := by
    rw [ae_all_iff]; intro q
    rw [ae_all_iff]; intro s
    exact (ae_ball_iff (countable_countableBasis ℂ)).2 fun B hB =>
      evt_shift hp hk hF θ q s (isOpen_of_mem_countableBasis hB).measurableSet
  have hK : IsCompact (tsupport θ.1) := θ.2.2.1.isCompact
  filter_upwards [hn, hn', he] with y h1 h2 h3
  refine ⟨h1, h2, fun T hT t ht => ?_⟩
  rcases hT with hT | hT
  · exact same_of_evt hK h1.full.st.1.2.1 (N22_1Fin.Starts.tendsto h1.full.st) h2.full.st.1.2.1
      (fun q s B hB => (h3 q s B hB).2) hT t ht
  · exact (same_of_evt hK h2.full.st.1.2.1 (N22_1Fin.Starts.tendsto h2.full.st) h1.full.st.1.2.1
      (fun q s B hB => (h3 q s B hB).1) hT t ht).symm

end IGBlueprint.Lib.N37_4Fin
