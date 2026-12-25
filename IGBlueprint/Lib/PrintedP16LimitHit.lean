import IGBlueprint.Lib.PrintedP16LimitField
import IGBlueprint.Lib.PrintedP16LimitHitTools
import IGBlueprint.Lib.N30_2Around
import IGBlueprint.Lib.N28_2FinMove
import IGBlueprint.Lib.N27_4_ShiftLaw
import IGBlueprint.Lib.N22_1FinMeas

/-!
# The conditional law of the field given the whole line before the hit time
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology QuantumZipper QuantumZipper.K3
open InteractingSLE InteractingSLE.LocalSets LQGMetric
open scoped NNReal ENNReal Real Classical Distributions

namespace IGBlueprint.PrintedIV.Limit

open IGBlueprint.Lib.N22_1 (liftRay)

/-! ## One sample -/

private theorem one_sample (V : Window) (p : Seed) (e : ℕ → PlaneRay) (s : ℕ → ℝ) (M : ℕ → Fld V)
    (N : Fld V) (habs : ∀ j, e j = (e (j+1)).absolute (s j))
    (hK : Continua fun j => (e j).trace (s j)) (h0 : ∀ j, Tendsto (e j).η atBot (𝓝 0))
    (hb : ∀ j, (e j).hasBanks p (s j)) (hc : ∀ j, CurveValues (e j) p (s j) (M j))
    {I : Type} (Lc : I → Set ℂ) (ψ : I → Test V) (hψ : ∀ i, tsupport (ψ i) ⊆ Lc i)
    (hcount : ∀ W : Set ℂ, IsOpen W → W ⊆ points V → ∀ c c' : Fld V,
      (∀ i, Lc i ⊆ W → c (ψ i) = c' (ψ i)) → ∀ φ : Test V, tsupport φ ⊆ W → c φ = c' φ)
    (hlim : ∀ i, Tendsto (fun j => M j (ψ i)) atTop (𝓝 (N (ψ i))))
    (hlap : ∀ i, Tendsto (fun j => M j (cmL V (ψ i))) atTop (𝓝 (N (cmL V (ψ i))))) :
    ∃ g : ℂ → ℝ, Harmonic (points V \ closure (⋃ j, (e j).trace (s j))) g ∧
      Represents N (points V \ closure (⋃ j, (e j).trace (s j))) g ∧
      ∀ j, ∀ w ∈ points V \ closure (⋃ j, (e j).trace (s j)),
        Bornology.IsBounded (connectedComponentIn ((e j).trace (s j))ᶜ w) →
        connectedComponentIn ((e j).trace (s j))ᶜ w ⊆ points V →
        g w = (e j).mean p (s j) w := by
  have hcut := fun j => IGBlueprint.PrintedIV.Domain.theorem_1_6_cut_off_mean p (e j) (s j) (M j)
    (hK.1 j).1 (hb j) (hc j)
  choose gs hgs hrep _ hcomp using hcut
  set A : Set ℂ := points V \ closure (⋃ j, (e j).trace (s j)) with hA
  have hAo : IsOpen A := V.isOpen.sdiff isClosed_closure
  have hsub : ∀ j, A ⊆ points V \ (e j).trace (s j) := fun j x hx =>
    ⟨hx.1, fun h => hx.2 (subset_closure (mem_iUnion.2 ⟨j, h⟩))⟩
  have hweak : ∀ φ : Test V, tsupport φ ⊆ A → N (cmL V φ) = 0 := by
    have h := hcount A hAo sdiff_subset (N.comp (cmL V)) 0 fun i hi => ?_
    · exact h
    show N (cmL V (ψ i)) = 0
    have hz : ∀ j, M j (cmL V (ψ i)) = 0 := by
      intro j
      have hs : tsupport (ψ i) ⊆ points V \ (e j).trace (s j) := ((hψ i).trans hi).trans (hsub j)
      rw [hrep j (cmL V (ψ i)) ((tsupport_cmL V (ψ i)).trans hs)]
      let φ : TestC := ⟨ψ i, (ψ i).contDiff, (ψ i).hasCompactSupport, subset_univ _⟩
      have e1 : (fun x => gs j x * cmL V (ψ i) x) = fun x => gs j x * cmTest φ x :=
        funext fun x => by rw [cmL_apply, cmTest_apply]; rfl
      rw [e1]
      exact HarmLoc.integral_mul_cmTest_of_harmonic (V.isOpen.sdiff (hK.1 j).1) (hgs j) φ hs
    exact tendsto_nhds_unique (hlap i) (tendsto_const_nhds.congr fun j => (hz j).symm)
  obtain ⟨g, hg, hr⟩ := harm_rep V N A hAo sdiff_subset hweak
  refine ⟨g, hg, hr, fun j w hw hbd hsubC => ?_⟩
  set C := connectedComponentIn ((e j).trace (s j))ᶜ w with hC
  set W : Set ℂ := C ∩ A with hW
  have hCo : IsOpen C := (hK.1 j).1.isOpen_compl.connectedComponentIn
  have hWo : IsOpen W := hCo.inter hAo
  have hWV : W ⊆ points V := inter_subset_right.trans sdiff_subset
  have hwW : w ∈ W := ⟨mem_connectedComponentIn (hsub j hw).2, hw⟩
  have hin : ∀ u ∈ W, ∀ k, j ≤ k → u ∉ (e k).trace (s k) ∧
      connectedComponentIn ((e k).trace (s k))ᶜ u ⊆ C := by
    intro u hu k hk
    refine ⟨(hsub k hu.2).2, ?_⟩
    rw [hC, connectedComponentIn_eq hu.1]
    exact connectedComponentIn_mono u (compl_subset_compl.2 (hK.2.1 hk))
  have hgk : ∀ k, j ≤ k → EqOn (gs k) ((e k).mean p (s k)) W := by
    intro k hk u hu
    obtain ⟨h1, h2⟩ := hin u hu k hk
    exact hcomp k u h1 (hbd.subset h2) (h2.trans hsubC) (mem_connectedComponentIn h1)
  have hstep : ∀ k, j ≤ k → EqOn ((e k).mean p (s k)) ((e j).mean p (s j)) W := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun u _ => rfl
    | succ k hk ih =>
      intro u hu
      rw [← ih hu]
      obtain ⟨h1, h2⟩ := hin u hu k hk
      obtain ⟨h3, h4⟩ := hin u hu (k+1) (hk.trans (Nat.le_succ k))
      have htr : (e k).trace (s k) = (e (k+1)).trace (s k) := by
        conv_lhs => rw [habs k]
        rw [IGBlueprint.Lib.N22_1.trace_absolute, min_self]
      have hu0 : u ≠ 0 := fun h => h1 (h ▸ mem_insert _ _)
      have hx1 : u ∉ (e (k+1)).exterior (s k) :=
        notMem_exterior _ _ (htr ▸ (hK.1 k).1) (htr ▸ h1) (htr ▸ hbd.subset h2)
      have hx2 : u ∉ (e (k+1)).exterior (s (k+1)) :=
        notMem_exterior _ _ (hK.1 (k+1)).1 h3 (hbd.subset h4)
      have e1 : (e k).mean p (s k) u = (e (k+1)).mean p (s k) u := by
        conv_lhs => rw [habs k]
        exact mean_stop _ p _ hx1 (exterior_nonempty _ (h0 (k+1)) hu0)
      rw [e1]
      exact mean_indep _ p hx2 hx1
  have heq : ∀ φ : Test V, tsupport φ ⊆ W → N φ = M j φ := by
    refine hcount W hWo hWV N (M j) fun i hi => ?_
    have hs : tsupport (ψ i) ⊆ W := (hψ i).trans hi
    have hev : ∀ᶠ k in atTop, M k (ψ i) = M j (ψ i) := by
      filter_upwards [eventually_ge_atTop j] with k hk
      rw [hrep k (ψ i) (hs.trans (inter_subset_right.trans (hsub k))),
        hrep j (ψ i) (hs.trans (inter_subset_right.trans (hsub j)))]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ tsupport (ψ i)
      · dsimp only
        rw [hgk k hk (hs hx), hstep k hk (hs hx), ← hgk j le_rfl (hs hx)]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    exact tendsto_nhds_unique (hlim i)
      (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  have hRg : Represents N W (gs j) := fun φ hφ => by
    rw [heq φ hφ]
    exact hrep j φ (hφ.trans (inter_subset_right.trans (hsub j)))
  have := rep_unique hWo hWV N (ContinuousOn.mono
      (fun x hx => (hg x hx).1.continuousAt.continuousWithinAt) inter_subset_right)
    (ContinuousOn.mono (fun x hx => (hgs j x hx).1.continuousAt.continuousWithinAt)
      (inter_subset_right.trans (hsub j)))
    (fun φ hφ => hr φ (hφ.trans inter_subset_right)) hRg hwW
  rw [this]
  exact hgk j le_rfl hwW

/-! ## The law of the field -/

private theorem gff_neg {U : Window} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → Fld U} {m : ℂ → ℝ} (hG : GFF P h (fun w => -m w)) : GFF P (fun ω => -h ω) m := by
  obtain ⟨hP, hh, hZ⟩ := hG
  have e : (fun (φ : Test U) ω => (-h ω) φ - ∫ w, m w * φ w) =
      fun φ ω => -(h ω φ - ∫ w, -m w * φ w) := by
    funext φ ω
    have e1 : (-h ω) φ = -(h ω φ) := rfl
    have e2 : ∫ w, -m w * φ w = -∫ w, m w * φ w := by
      simp only [neg_mul, integral_neg]
    rw [e1, e2]; ring
  have hm : Measurable fun f : Fld U => -f := by
    rw [IGBlueprint.Lib.N25_2.measurable_fld_iff]
    intro φ
    exact (IGBlueprint.Lib.N25_2.measurable_eval φ).neg
  refine ⟨hP, hm.comp hh, ?_⟩
  rw [e]
  refine ⟨fun φ => (hZ.measurable φ).neg, ?_, fun φ => ?_, fun φ ψ => ?_⟩
  · have h1 := hZ.gaussian.smul (fun _ => (-1 : ℝ))
    simpa only [neg_smul, one_smul] using h1
  · rw [integral_neg, hZ.centered, neg_zero]
  · rw [ProbabilityTheory.covariance_fun_neg_left, ProbabilityTheory.covariance_fun_neg_right,
      neg_neg]
    exact hZ.covariance_eq φ ψ

/-- The increasing sigma-fields and the continua along an exhaustion. -/
def StepA : Prop :=
  ∀ κ α β : ℝ, 4 < κ → α < chi κ →
  ∀ (U : Window) (m : ℂ → ℝ) (z : ℂ), Greenian U → U ≠ ⊤ → IsConnected (points U) →
    Harmonic (points U) m → z ∈ points U →
  ∀ W : ℕ → Window, Exhausts (around U z) W →
  ∀ J : Measure (Ray × Fld U), PrintedCounter κ α β U m z W J →
  ∀ L : ℕ → Ray × Fld U → PlaneRay, Lifted κ α β U m z W J L →
    let s : ℕ → Ray × Fld U → ℝ := fun j x => (x.1 j).exitTime (W j)
    Monotone (fun j => readSigma J (fun x => (s j x, L j x))) ∧
      ∀ᵐ x ∂J, Continua (fun j => (L j x).trace (s j x))

/-- The statement at the hit time, from the increasing information, the convergence of the variances
and of the Gaussian conditional laws. -/
theorem hit_time_of_stepA (hGL : GreenLimitStmt) (hC : CharLimitStmt) (hA : StepA) : HitTimeStmt := by
  intro κ α β hκ hα U m z hG hU hc hm hz W hW J hJ L hL s A
  obtain ⟨hmono, hcont⟩ := hA κ α β hκ hα U m z hG hU hc hm hz W hW J hJ L hL
  set D := around U z with hD
  set h : Ray × Fld U → Fld D := fun x => moveField D z 0 x.2 with hh
  have hpD : properData D (fun w => m (w + z)) := by
    have := IGBlueprint.Lib.N30_2Around.properData_around (m := m) (z := z) 0 hG hU hc hm hz
    simpa only [add_zero] using this
  have hVU : ∀ w ∈ points D, w + z ∈ points U := by
    intro w hw
    rw [hD, IGBlueprint.Lib.N30_2Around.points_around hU z] at hw
    exact hw
  have hmove : Measurable fun f : Fld U => moveField D z 0 f := by
    rw [IGBlueprint.Lib.N25_2.measurable_fld_iff]
    intro φ
    simp_rw [IGBlueprint.Lib.N28_2Fin.moveField_apply hVU]
    exact (IGBlueprint.Lib.N25_2.measurable_eval _).add_const _
  have hnegm : Measurable fun f : Fld U => -f := by
    rw [IGBlueprint.Lib.N25_2.measurable_fld_iff]
    intro φ
    exact (IGBlueprint.Lib.N25_2.measurable_eval φ).neg
  have hflip : Measurable (flipIn U) := measurable_fst.prodMk (hnegm.comp measurable_snd)
  have hseen : Measurable (seenFromIn U z) := measurable_fst.prodMk (hmove.comp measurable_snd)
  set S : Ray × Fld U → Ray × Fld D := fun x => seenFromIn U z (flipIn U x) with hS
  have hSm : Measurable S := hseen.comp hflip
  have hcs : counterSeen U z J = J.map S := by
    unfold counterSeen
    rw [Measure.map_map hseen hflip]
    rfl
  obtain ⟨-, -, hP, -, hpres⟩ := hJ
  have hJprob : IsProbabilityMeasure J := by
    rw [hcs] at hP
    exact (Measure.isProbabilityMeasure_map_iff hSm.aemeasurable).1 hP
  have hpr : ∀ j, Measurable fun y : Ray × Fld D => (y.1 j, y.2) := fun j =>
    ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
  have hlaw : HasLawOn J h (gffLaw D (fun w => m (w + z))) := by
    have hml : LocallyIntegrableOn (fun w => m (w + z)) (points D) := by
      have hc' : ContinuousOn (fun w => m (w + z)) (points D) := fun w hw =>
        (hpD.2.2.2.2 w hw).1.continuousAt.continuousWithinAt
      exact hc'.locallyIntegrableOn D.isOpen.measurableSet
    have hml' : LocallyIntegrableOn (fun w => -m (w + z)) (points D) := hml.neg
    have h1 : GFF J (fun x => (S x).2) (fun w => -m (w + z)) := by
      refine IGBlueprint.Lib.N22_1Fin.gff_map hml' (hpres 0).1 hJprob
        (measurable_snd.comp hSm) ?_
      rw [hcs, Measure.map_map (hpr 0) hSm, Measure.map_map measurable_snd ((hpr 0).comp hSm)]
      rfl
    have h2 := gff_neg (m := fun w => m (w + z)) h1
    have e : (fun x => -(S x).2) = h := by
      funext x
      ext φ
      change -(moveField D z 0 (-x.2) φ) = moveField D z 0 x.2 φ
      rw [IGBlueprint.Lib.N28_2Fin.moveField_apply hVU, IGBlueprint.Lib.N28_2Fin.moveField_apply hVU]
      have e1 : ∀ ψ : Test U, (-x.2) ψ = -(x.2 ψ) := fun _ => rfl
      rw [e1]
      ring
    rw [e] at h2
    exact ⟨h2.2.1.aemeasurable, IGBlueprint.Lib.N27_4.link_gff_law hpD.1.2 hml h2⟩
  have hadm : ∀ᵐ x ∂J, ∀ j, Tendsto (L j x).η atBot (𝓝 0) := by
    rw [ae_all_iff]
    intro j
    have h1 : ∀ᵐ y ∂((counterSeen U z J).map fun y => (y.1 j, y.2)),
        y.1.admissibleTo (y.1.exitTime (W j)) := (hpres j).2.1.mono fun y hy => hy.2.1
    rw [hcs, Measure.map_map (hpr j) hSm] at h1
    have h2 := ae_of_ae_map ((hpr j).comp hSm).aemeasurable h1
    filter_upwards [h2, (hL j).1] with x hx hx'
    obtain ⟨n, hn⟩ := hx'.1
    have h3 : Tendsto (x.1 j).η atBot (𝓝 0) := hx.1.1
    refine h3.congr' ?_
    filter_upwards [eventually_le_atBot (s j x)] with t ht
    rw [hn]
    change (x.1 j).η t = (x.1 j).η (min (s j x) t)
    rw [min_eq_right ht]
  choose M hMa hMg using fun j => (hL j).2.2
  set G : ℕ → MeasurableSpace (Ray × Fld U) := fun j => readSigma J (fun x => (s j x, L j x)) with hGd
  have hGle : ∀ j, G j ≤ (inferInstance : MeasurableSpace (Ray × Fld U)) := fun j =>
    MeasurableSpace.generateFrom_le fun B hB => hB.1
  obtain ⟨N', hN', hlim⟩ := field_limit hGL hC D hpD.1 (fun w => m (w + z)) hpD.2.2.2.2
    (Ray × Fld U) J h hlaw G hmono hGle (fun j x => -M j x) (fun j x => (L j x).trace (s j x)) hcont
    hMg
  refine ⟨fun x => -N' x, by simpa only [neg_neg] using hN', ?_⟩
  obtain ⟨I, hI, Lc, ψ, hψ, hcount⟩ := exists_countable_tests_window D
  have hl : ∀ φ : Test D, ∀ᵐ x ∂J, Tendsto (fun j => M j x φ) atTop (𝓝 ((-N' x) φ)) := by
    intro φ
    filter_upwards [hlim φ] with x hx
    have h1 := hx.neg
    have e1 : ∀ j, -((-M j x) φ) = M j x φ := fun j => neg_neg (M j x φ)
    simp only [e1] at h1
    exact h1
  have hlim1 : ∀ᵐ x ∂J, ∀ i, Tendsto (fun j => M j x (ψ i)) atTop (𝓝 ((-N' x) (ψ i))) :=
    ae_all_iff.2 fun i => hl _
  have hlim2 : ∀ᵐ x ∂J, ∀ i,
      Tendsto (fun j => M j x (cmL D (ψ i))) atTop (𝓝 ((-N' x) (cmL D (ψ i)))) :=
    ae_all_iff.2 fun i => hl _
  have habs : ∀ᵐ x ∂J, ∀ j, L j x = (L (j+1) x).absolute (s j x) :=
    ae_all_iff.2 fun j => (hL j).1.mono fun x hx => hx.2
  have hval : ∀ᵐ x ∂J, ∀ j, (L j x).hasBanks (Seed.counter κ α β) (s j x) ∧
      CurveValues (L j x) (Seed.counter κ α β) (s j x) (M j x) :=
    ae_all_iff.2 fun j => (hMa j).mono fun x hx => ⟨hx.1.1, hx.2⟩
  filter_upwards [hcont, hlim1, hlim2, habs, hval, hadm] with x hx1 hx2 hx3 hx4 hx5 hx6
  exact one_sample D (Seed.counter κ α β) (fun j => L j x) (fun j => s j x) (fun j => M j x) (-N' x)
    hx4 hx1 hx6 (fun j => (hx5 j).1) (fun j => (hx5 j).2) Lc ψ hψ hcount hx2 hx3

end IGBlueprint.PrintedIV.Limit
