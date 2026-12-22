import IGBlueprint.Lib.N27_5SitesBase
import IGBlueprint.Lib.N27_5SitesSeam
import IGBlueprint.Lib.N27_5SitesBorel
import IGBlueprint.Lib.N27_5SitesRuns
import IGBlueprint.Lib.N29_2ChartPullback

/-! Node 27.5, the sites part: one Borel test on fields, points and curves that reads,
in every proper domain, whether the exit paths have the curve as a run. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1 N25_2 N21_2 N21_3 N20_0 InteractingSLE.GFF

/-- A translated field is a Borel function of the field and of the translation. -/
theorem exists_translate_read (D A : Window) :
    ∃ Φ : Fld D × ℂ → Fld A, Measurable Φ ∧
      ∀ (g : Fld D) (z : ℂ), (∀ w ∈ points A, w + z ∈ points D) → Φ (g, z) = moveField A z 0 g := by
  set S : Set ℂ := {z | ∀ w ∈ points A, w + z ∈ points D} with hSdef
  have hS : MeasurableSet S := by
    have : LocallyCompactSpace (points A) := A.isOpen.locallyCompactSpace
    let K := CompactExhaustion.choice (points A)
    have e : S = ⋂ n, {z | ∀ w ∈ Subtype.val '' K n, w + z ∈ points D} := by
      ext z
      simp only [hSdef, mem_setOf_eq, mem_iInter]
      constructor
      · rintro h n _ ⟨w, _, rfl⟩
        exact h _ w.2
      · intro h w hw
        obtain ⟨n, hn⟩ := K.exists_mem ⟨w, hw⟩
        exact h n w ⟨_, hn, rfl⟩
    rw [e]
    refine MeasurableSet.iInter fun n => IsOpen.measurableSet ?_
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    refine ((K.isCompact n).image continuous_subtype_val).eventually_forall_of_forall_eventually
      fun w hw => ?_
    have hc : Continuous fun q : ℂ × ℂ => q.2 + q.1 := continuous_snd.add continuous_fst
    exact hc.continuousAt.preimage_mem_nhds (D.isOpen.mem_nhds (hy w hw))
  have hF : Measurable fun p : Fld D × S =>
      pullAdd A (fun w => w + (p.2 : ℂ)) (fun _ => 0) p.1 :=
    N29_2.measurable_pullAdd_chartFamily (U := D) (V := A) (fun (z : S) w => w + (z : ℂ))
      (fun _ _ => 0) (fun z => (differentiable_id.add_const _).differentiableOn)
      (fun z => (add_left_injective (z : ℂ)).injOn) (fun z w hw => z.2 w hw)
      (fun w _ => measurable_const.add measurable_subtype_coe) (fun _ => continuousOn_const)
      (fun _ _ => measurable_const)
  refine ⟨fun x => if h : x.2 ∈ S then pullAdd A (fun w => w + x.2) (fun _ => 0) x.1
    else Classical.arbitrary (Fld A), ?_, fun g z hz => ?_⟩
  · have hT : MeasurableSet {x : Fld D × ℂ | x.2 ∈ S} := hS.preimage measurable_snd
    refine Measurable.dite (s := {x : Fld D × ℂ | x.2 ∈ S})
      (f := fun x => pullAdd A (fun w => w + x.1.2) (fun _ => 0) x.1.1)
      (g := fun _ => Classical.arbitrary (Fld A)) ?_ measurable_const hT
    have h1 : Measurable fun x : {x : Fld D × ℂ | x.2 ∈ S} =>
        ((x.1.1, ⟨x.1.2, x.2⟩) : Fld D × S) :=
      (measurable_fst.comp measurable_subtype_coe).prodMk
        ((measurable_snd.comp measurable_subtype_coe).subtype_mk)
    exact hF.comp h1
  · exact dif_pos hz

/-- For any countable family of exit windows with local kernels, a seed translated to zero has a
conditional law of its code curves whose positivity on runs is read by those kernels. -/
theorem kernel_reading {k : ℝ} (hk : flowing k) (Bf Of A : ℕ → Window)
    (hBO : ∀ n, 0 ∈ points (Bf n) ∧ IsConnected (points (Bf n)) ∧ insideCompactly (Bf n) (Of n) ∧
      Bornology.IsBounded (points (Of n)))
    (hcov : ∀ K G : Set ℂ, IsCompact K → IsConnected K → (0 : ℂ) ∈ K → IsOpen G → K ⊆ G →
      ∃ n, K ⊆ points (Bf n) ∧ closure (points (Of n)) ⊆ G)
    (κ : ∀ n, Kernel (Fld (A n)) PlaneRay) (hκ : ∀ n, IsMarkovKernel (κ n))
    (hκc : ∀ n a, ∀ᵐ e ∂κ n a, e ∈ planeCont)
    (hgiv : ∀ n (U : Window) (m : ℂ → ℝ), properData U m → Of n ≤ U →
      Given (exitJoint (Seed.flow k 0 0) m (Bf n) U) Prod.snd Prod.fst
        (fun f => κ n (restrictDist (A n) f)))
    {U D : Window} (hU : Disk U) (hD : Disk D) (hDU : insideCompactly D U)
    {z : ℂ} (hz : z ∈ points D) (β : ℝ) :
    let W := around U z
    let μ := maximal (.flow k 0 0) W (fun _ => β * chi k)
    ∃ K : Fld W → Measure OpenPath,
      Given μ Prod.snd (fun y => Ray.code W y.1) K ∧
      ∀ᵐ f ∂μ.map Prod.snd, ∀ J : Curve, J.Simple → J.Nontrivial →
        ((∃ n, (∀ w ∈ closure (points (Of n)), w + z ∈ points D) ∧
          0 < κ n (restrictDist (A n) f) {e | Runs D ((pathAt (Bf n) e).map (translate z)) J}) ↔
          0 < K f {a | ∃ i : ℕ, Runs D ((a i).map (translate z)) J}) := by
  intro W μ
  have hp : (Seed.flow k 0 0).good := ⟨hk.1, by
    show -2 < 2 - k + fullTurn * 0 / lam k
    rw [mul_zero, zero_div]
    linarith [hk.2]⟩
  have hmk : ∀ n, IsMarkovKernel (κ n) := hκ
  obtain ⟨_, hW, hDW, hSW⟩ := flow_data hk hU hDU hz β
  obtain ⟨hex, hμp, hae, hlaw⟩ := maximal_exit_law hp hW
  obtain ⟨L, hL, hG⟩ := exists_ray_kernel μ (hae.mono fun x hx i => (hx.2 i).1)
  let V := exhauster W
  let code : Ray → OpenPath := fun γ i => pathAt (V i) (γ i)
  have hcode : Measurable code :=
    measurable_pi_iff.2 fun i => (measurable_pathAt (V i)).comp (measurable_pi_apply i)
  haveI := hμp
  haveI := hL
  have hce : (fun y : MaxPair W => Ray.code W y.1) =ᵐ[μ] fun y => code y.1 := by
    filter_upwards [hae] with x hx
    funext i
    have h := (hx.2 i).1
    simp only [code, pathAt, planeContinuous, if_pos h.1]
    exact (prefixRead_eq h _).symm
  refine ⟨fun f => (L f).map code, given_map hG hcode hce, ?_⟩
  have hgood : ∀ᵐ f ∂μ.map Prod.snd, ∀ᵐ γ ∂L f, ∀ i,
      γ i ∈ PrefixRegular ∧ (γ i).stoppedAt (V i) :=
    given_ae L hG (P := fun _ γ => ∀ i, γ i ∈ PrefixRegular ∧ (γ i).stoppedAt (V i))
      (hae.mono fun x hx => hx.2)
  have hstop : ∀ᵐ f ∂μ.map Prod.snd, ∀ n i, insideCompactly (Of n) (V i) →
      (L f).map (fun γ => (planeContinuous (γ i)).exitRay (Bf n)) =
        κ n (restrictDist (A n) f) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ?_
    by_cases hni : insideCompactly (Of n) (V i)
    swap
    · exact ae_of_all _ fun f h => absurd h hni
    have hOW : Of n ≤ W := fun w hw =>
      (hex.1 i).1.2.2.2 (subset_closure (hni.2 (subset_closure hw)))
    have hBW : exitWindow (Bf n) W := ⟨(hBO n).1, (hBO n).2.1, (hBO n).2.2.1.1,
      (hBO n).2.2.1.2.trans (subset_closure.trans
        (hni.2.trans (subset_closure.trans (hex.1 i).1.2.2.2)))⟩
    have hBi : insideCompactly (Bf n) (V i) := ⟨(hBO n).2.2.1.1,
      (hBO n).2.2.1.2.trans (subset_closure.trans hni.2)⟩
    have hg : Measurable fun γ : Ray => (planeContinuous (γ i)).exitRay (Bf n) :=
      (measurable_exitRay_version (Bf n)).comp (measurable_pi_apply i)
    have hgc : ∀ γ : Ray, (planeContinuous (γ i)).exitRay (Bf n) ∈ planeCont := by
      intro γ
      have h := planeContinuous_cont (γ i)
      have hmin : Continuous fun r : ℝ => min ((planeContinuous (γ i)).exitTime (Bf n)) r :=
        continuous_const.min continuous_id
      exact ⟨⟨h.1.1.comp hmin, h.1.2.comp hmin⟩, h.2.comp hmin⟩
    have hr : Measurable (restrictDist (A n) (D := W)) := measurable_restrictDist (A n)
    haveI : IsMarkovKernel ((κ n).comap _ hr) := Kernel.IsMarkovKernel.comap _ hr
    refine (given_exit_unique L hG hg hgc ((κ n).comap _ hr) (fun f => hκc n _)
      (hlaw (Bf n) i hBW hBi) (hgiv n W _ hW hOW)).mono fun f hf _ => ?_
    exact hf
  filter_upwards [hgood, hstop] with f hf hfs J hJ hJn
  have hmeas : ∀ (B : Window), MeasurableSet
      {e : PlaneRay | Runs D ((pathAt B e).map (translate z)) J} := by
    intro B
    have h := (measurableSet_runs D).preimage
      ((measurable_pathAt B).prodMk (measurable_const (a := (z, J))))
    simpa only [preimage_setOf_eq, hJ, true_and] using h
  have hcm : MeasurableSet {a : OpenPath | ∃ i : ℕ, Runs D ((a i).map (translate z)) J} := by
    rw [setOf_exists]
    refine MeasurableSet.iUnion fun i => ?_
    have h := (measurableSet_runs D).preimage
      ((measurable_pi_apply (X := fun _ : ℕ => Curve) i).prodMk (measurable_const (a := (z, J))))
    simpa only [preimage_setOf_eq, hJ, true_and] using h
  have hK : (L f).map code {a | ∃ i : ℕ, Runs D ((a i).map (translate z)) J} =
      L f {γ | ∃ i : ℕ, Runs D ((pathAt (V i) (γ i)).map (translate z)) J} := by
    rw [Measure.map_apply hcode hcm]
    rfl
  have hin : ∀ n, (∀ w ∈ closure (points (Of n)), w + z ∈ points D) →
      ∃ i, closure (points (Of n)) ⊆ points (V i) := by
    intro n hn
    have hc : IsCompact (closure (points (Of n))) :=
      (hBO n).2.2.2.isCompact_closure
    have hsub : closure (points (Of n)) ⊆ ⋃ i, points (V i) := by
      rw [hex.2]
      exact hSW _ hn
    have hmono : Monotone fun i => points (V i) := monotone_nat_of_le_succ fun i =>
      subset_closure.trans (hex.1 i).2.2
    exact hc.elim_directed_cover _ (fun i => (V i).isOpen) hsub hmono.directed_le
  have hpush : ∀ n i, insideCompactly (Of n) (V i) →
      L f {γ | Runs D ((pathAt (Bf n) (γ i)).map (translate z)) J} =
        κ n (restrictDist (A n) f) {e | Runs D ((pathAt (Bf n) e).map (translate z)) J} := by
    intro n i hni
    have hg : Measurable fun γ : Ray => (planeContinuous (γ i)).exitRay (Bf n) :=
      (measurable_exitRay_version (Bf n)).comp (measurable_pi_apply i)
    rw [← hfs n i hni, Measure.map_apply hg (hmeas (Bf n))]
    refine measure_congr ?_
    filter_upwards [hf] with γ hγ
    have hBV : Bf n ≤ V i := fun w hw =>
      hni.2 (subset_closure ((hBO n).2.2.1.2 (subset_closure hw)))
    have h := pathAt_exitRay (hγ i).1 (hγ i).2 (hBO n).1 hBV
    exact propext (show Runs D ((pathAt (Bf n) (γ i)).map (translate z)) J ↔
      Runs D ((pathAt (Bf n) ((planeContinuous (γ i)).exitRay (Bf n))).map (translate z)) J by
        rw [h])
  have hiff : ∀ᵐ γ ∂L f, ∀ i, Runs D ((pathAt (V i) (γ i)).map (translate z)) J ↔
      ∃ n, closure (points (Of n)) ⊆ points (V i) ∧
        (∀ w ∈ closure (points (Of n)), w + z ∈ points D) ∧
        Runs D ((pathAt (Bf n) (γ i)).map (translate z)) J := by
    filter_upwards [hf] with γ hγ i
    exact runs_exit_iff (hγ i).1 (hγ i).2 (hex.1 i).1.1 Bf Of
      (fun n => ⟨(hBO n).1, (hBO n).2.1, (hBO n).2.2.1⟩) hcov
  rw [hK]
  constructor
  · rintro ⟨n, hn, hpos⟩
    obtain ⟨i, hi⟩ := hin n hn
    have hni : insideCompactly (Of n) (V i) :=
      ⟨(hBO n).2.2.2.isCompact_closure, hi⟩
    rw [← hpush n i hni] at hpos
    refine lt_of_lt_of_le hpos (measure_mono_ae ?_)
    filter_upwards [hiff] with γ hγ h
    exact ⟨i, (hγ i).2 ⟨n, hi, hn, h⟩⟩
  · intro hpos
    have h2 : 0 < L f (⋃ i, ⋃ n, {γ | closure (points (Of n)) ⊆ points (V i) ∧
        (∀ w ∈ closure (points (Of n)), w + z ∈ points D) ∧
        Runs D ((pathAt (Bf n) (γ i)).map (translate z)) J}) := by
      refine lt_of_lt_of_le hpos (measure_mono_ae ?_)
      filter_upwards [hiff] with γ hγ h
      obtain ⟨i, hi⟩ := h
      exact mem_iUnion.2 ⟨i, mem_iUnion.2 ((hγ i).1 hi)⟩
    obtain ⟨i, h3⟩ := exists_measure_pos_of_not_measure_iUnion_null h2.ne'
    obtain ⟨n, h4⟩ := exists_measure_pos_of_not_measure_iUnion_null h3.ne'
    obtain ⟨γ, hi, hn, _⟩ := nonempty_of_measure_ne_zero h4.ne'
    have hni : insideCompactly (Of n) (V i) :=
      ⟨(hBO n).2.2.2.isCompact_closure, hi⟩
    refine ⟨n, hn, ?_⟩
    rw [← hpush n i hni]
    exact lt_of_lt_of_le h4 (measure_mono fun γ h => h.2.2)

theorem sites {k : ℝ} (hk : flowing k) : ∃ R : Test, Sites k R := by
  obtain ⟨Bf, Of, hBO, hcov⟩ := exists_window_family
  have hp : (Seed.flow k 0 0).good := ⟨hk.1, by
    show -2 < 2 - k + fullTurn * 0 / lam k
    rw [mul_zero, zero_div]
    linarith [hk.2]⟩
  choose A hAO hBA κ hκ hκc hgiv using fun n => local_kernel hp (hBO n).1 (hBO n).2.1
    (hBO n).2.2.1 (hBO n).2.2.2
  choose Φ hΦm hΦ using fun (D : Window) n => exists_translate_read D (A n)
  have hmk : ∀ n, IsMarkovKernel (κ n) := hκ
  let R : Test := fun D g z J => z ∈ points D ∧ J.Simple ∧
    ∃ n, (∀ w ∈ closure (points (Of n)), w + z ∈ points D) ∧
      0 < κ n (Φ D n (g, z)) {e | J.Simple ∧ Runs D ((pathAt (Bf n) e).map (translate z)) J}
  refine ⟨R, ?_, ?_⟩
  · intro D _
    have hm : ∀ n, MeasurableSet {x : Fld D × ℂ × Curve |
        0 < κ n (Φ D n (x.1, x.2.1))
          {e | x.2.2.Simple ∧ Runs D ((pathAt (Bf n) e).map (translate x.2.1)) x.2.2}} := by
      intro n
      have hS : MeasurableSet {y : (Fld D × ℂ × Curve) × PlaneRay |
          y.1.2.2.Simple ∧ Runs D ((pathAt (Bf n) y.2).map (translate y.1.2.1)) y.1.2.2} :=
        (measurableSet_runs D).preimage (((measurable_pathAt (Bf n)).comp measurable_snd).prodMk
          (measurable_fst.snd.fst.prodMk measurable_fst.snd.snd))
      have hf := (Kernel.measurable_kernel_prodMk_left (κ := (κ n).comap
        (fun x : Fld D × ℂ × Curve => Φ D n (x.1, x.2.1))
        ((hΦm D n).comp (measurable_fst.prodMk measurable_snd.fst))) hS)
      exact measurableSet_lt measurable_const hf
    have hz : MeasurableSet {x : Fld D × ℂ × Curve | x.2.1 ∈ points D} :=
      D.isOpen.measurableSet.preimage measurable_snd.fst
    have hJ : MeasurableSet {x : Fld D × ℂ × Curve | x.2.2.Simple} :=
      N4_5I.measurableSet_simple.preimage measurable_snd.snd
    have hO : ∀ n, MeasurableSet {x : Fld D × ℂ × Curve |
        ∀ w ∈ closure (points (Of n)), w + x.2.1 ∈ points D} := by
      intro n
      have ho : IsOpen {y : ℂ | ∀ w ∈ closure (points (Of n)), w + y ∈ points D} := by
        refine isOpen_iff_mem_nhds.2 fun y hy => ?_
        refine (hBO n).2.2.2.isCompact_closure.eventually_forall_of_forall_eventually fun w hw => ?_
        have hc : Continuous fun q : ℂ × ℂ => q.2 + q.1 := continuous_snd.add continuous_fst
        exact hc.continuousAt.preimage_mem_nhds (D.isOpen.mem_nhds (hy w hw))
      exact ho.measurableSet.preimage measurable_snd.fst
    have e : {x : Fld D × ℂ × Curve | R D x.1 x.2.1 x.2.2} =
        {x | x.2.1 ∈ points D} ∩ ({x | x.2.2.Simple} ∩ ⋃ n,
          ({x | ∀ w ∈ closure (points (Of n)), w + x.2.1 ∈ points D} ∩
            {x | 0 < κ n (Φ D n (x.1, x.2.1))
              {e | x.2.2.Simple ∧ Runs D ((pathAt (Bf n) e).map (translate x.2.1)) x.2.2}})) := by
      ext x
      simp only [R, mem_setOf_eq, mem_inter_iff, mem_iUnion]
    rw [e]
    exact hz.inter (hJ.inter (MeasurableSet.iUnion fun n => (hO n).inter (hm n)))
  · intro U D hU hD hDU z hz β W μ
    obtain ⟨_, _, hDW, _⟩ := flow_data hk hU hDU hz β
    obtain ⟨K, hK, h⟩ := kernel_reading hk Bf Of A hBO hcov κ hκ hκc hgiv hU hD hDU hz β
    refine ⟨K, hK, ?_⟩
    filter_upwards [h] with f hf J hJ hJn
    have hread : ∀ n, (∀ w ∈ closure (points (Of n)), w + z ∈ points D) →
        Φ D n (moveField D (-z) 0 f, z) = restrictDist (A n) f := by
      intro n hn
      have hA : ∀ w ∈ points (A n), w + z ∈ points D := fun w hw =>
        hn w (subset_closure ((hAO n).2 (subset_closure hw)))
      rw [hΦ D n _ _ hA, moveField_back f hA hDW]
    rw [← hf J hJ hJn]
    constructor
    · rintro ⟨_, _, n, hn, hpos⟩
      rw [hread n hn] at hpos
      simp only [hJ, true_and] at hpos
      exact ⟨n, hn, hpos⟩
    · rintro ⟨n, hn, hpos⟩
      refine ⟨hz, hJ, n, hn, ?_⟩
      rw [hread n hn]
      simp only [hJ, true_and]
      exact hpos

end IGBlueprint.Lib.N27_5
