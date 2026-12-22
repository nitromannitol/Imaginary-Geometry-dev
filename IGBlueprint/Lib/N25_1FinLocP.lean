import IGBlueprint.Lib.N25_1FinRays
import IGBlueprint.Lib.N26_1FinLabel

/-!
# Node 25.1: rays in a proper window are local

`RayLoc`: along windows `W k` exhausting the component of `O` at the seed, the ray stopped at the
exit of `W k` is read from a local σ-algebra together with the field in `O`. In a proper window
(`rayLoc_proper`) the stopped ray itself generates the local σ-algebra.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open N22_1Fin LQGMetric LQGMetric.MarkovZB

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The ray stopped at the exits of `W k`, turned by `N`, is read from local events and from the
field in `O`. -/
def RayLoc (b : Background) (P : Measure Ω) (h : Ω → Fld b.U) (V : Window) (γ : Ω → Ray)
    (N : Ω → ℤ) (O : Window) (W : ℕ → Window) : Prop :=
  ∃ S : ℕ → MeasurableSpace Ω, Monotone S ∧ (∀ k, LocS (observed h) (sees b h O) (S k) P) ∧
    (∀ k, S k ≤ cmp (observed fun x => (h x, γ x)) P) ∧
    ∀ k, Measurable[Com (S k ⊔ sees b h O) P] fun x => (Ray.stop V (W k) (γ x)).addIndex (N x)

/-- What is used of the exits from a proper window. -/
structure ExitLaws (p : Seed) (V : Window) (m : ℂ → ℝ) : Prop where
  data : properData V m
  ex : Exhausts V (exhauster V)
  pres : ∀ W, exitWindow W V → ExitPrescription p m W (exitJoint p m W V)
  restr : ∀ W O, exitWindow W V → exitWindow O V → insideCompactly W O →
    (exitJoint p m O V).map (exitRestrict W) = exitJoint p m W V
  max : Maximal p V m (exhauster V) (maximal p V m)

theorem mem_shut {U : Window} {z w : ℂ} {W : Window} {hT : IsClosed (shut z W)}
    (h : w + z ∈ (off U (shut z W) hT : Set ℂ)) :
    w ∈ points (around U z) ∧ w ∉ closure (points W) :=
  ⟨mem_around.2 (mem_off_shut h).1, (mem_off_shut h).2⟩

theorem inside_around {U O W : Window} {z : ℂ} (hO : O ≤ U) (hc : IsCompact (closure (points W)))
    (hs : ∀ w ∈ closure (points W), w + z ∈ points O) : insideCompactly W (around U z) :=
  ⟨hc, fun w hw => mem_around.2 (hO (hs w hw))⟩

theorem addIndex_zero' (e : PlaneRay) : e.addIndex 0 = e := by
  cases e
  simp only [PlaneRay.addIndex, PlaneRay.mk.injEq, and_true]
  funext s; push_cast; ring

variable {p : Seed} {z : ℂ} {c : ℝ} {m' : ℂ → ℝ} {γ : Ω → Ray} {b : Background}
  {h : Ω → Fld b.U} {r : ℝ}

theorem rg_proper {V : Window} (hE : ExitLaws p V m') {X : Ω → Fld V}
    (hlaw : HasLawOn P (fun x => (γ x, X x)) (maximal p V m')) : ∀ᵐ x ∂P, Rg p V (γ x) := by
  have h1 : ∀ᵐ y ∂maximal p V m', Ray.consistent (exhauster V) y.1 := hE.max.2.1
  have h2 : ∀ᵐ y ∂maximal p V m', ∀ n, Adm p (exhauster V n) (y.1 n) := ae_all_iff.2 fun n => by
    have h3 := ae_adm (hE.pres _ (hE.ex.1 n).1)
    rw [← (hE.max.2.2 n).2] at h3
    exact ae_of_ae_map (hE.max.2.2 n).1 h3
  rw [← hlaw.2] at h1 h2
  filter_upwards [ae_of_ae_map hlaw.1 h1, ae_of_ae_map hlaw.1 h2] with x a1 a2
  exact ⟨hE.ex, a2, a1⟩

/-- The law of the stopped ray with the field. -/
theorem law_stop {V W : Window} (hE : ExitLaws p V m') {X : Ω → Fld V}
    (hlaw : HasLawOn P (fun x => (γ x, X x)) (maximal p V m')) (hW : exitWindow W V) :
    HasLawOn P (fun x => (Ray.stop V W (γ x), X x)) (exitJoint p m' W V) := by
  obtain ⟨n, hn⟩ := exists_level hE.ex hW.2.2
  have hWn : insideCompactly W (exhauster V n) := ⟨hW.2.2.1, hn⟩
  have h1 : HasLawOn P (fun x => (γ x n, X x)) (exitJoint p m' (exhauster V n) V) := by
    have h2 := hE.max.2.2 n
    rw [← hlaw.2] at h2
    refine ⟨h2.1.comp_aemeasurable hlaw.1, ?_⟩
    rw [← h2.2, AEMeasurable.map_map_of_aemeasurable h2.1 hlaw.1]
    rfl
  have h3 : AEMeasurable (exitRestrict (U := V) W) (exitJoint p m' (exhauster V n) V) :=
    aemeasurable_exitRestrict (ae_good (hE.pres _ (hE.ex.1 n).1)) W
  have h4 := hE.restr W _ hW (hE.ex.1 n).1 hWn
  rw [← h1.2] at h3 h4
  have h5 : (fun x => (Ray.stop V W (γ x), X x)) =ᵐ[P]
      exitRestrict W ∘ fun x => (γ x n, X x) := by
    filter_upwards [rg_proper hE hlaw] with x hx
    show (Ray.stop V W (γ x), X x) = ((γ x n).exitRay W, X x)
    rw [hx.stop_eq hW.1 hW.2.2 (subset_closure.trans hn)]
  refine ⟨(h3.comp_aemeasurable h1.1).congr h5.symm, ?_⟩
  rw [Measure.map_congr h5, ← AEMeasurable.map_map_of_aemeasurable h3 h1.1, h4]

theorem isClosed_trace {e : PlaneRay} {W : Window} (he : Adm p W e) (t : ℝ) :
    IsClosed (e.trace t) :=
  N21_3.isClosed_trace e t he.tendsto he.continuous_η.continuousOn

/-- **Proper windows.** -/
theorem rayLoc_proper [IsProbabilityMeasure P] (F : Fd b P h r)
    (hE : ExitLaws p (around b.U z) m')
    (hγ : AEMeasurable γ P)
    (hlaw : HasLawOn P (fun x => (γ x, moveField (around b.U z) z c (h x)))
      (maximal p (around b.U z) m')) {O : Window} (hO : O ≤ b.U) {W : ℕ → Window}
    (hW : Wins O z W) : RayLoc b P h (around b.U z) γ (fun _ => 0) O W := by
  set V := around b.U z with hV
  have hr := rg_proper hE hlaw
  have hin : ∀ k, insideCompactly (W k) V := fun k => inside_around hO (hW.cpt k) (hW.sub k)
  have hex : ∀ k, exitWindow (W k) V := fun k => ⟨hW.zero k, hW.conn k, hin k⟩
  have hF := fun k => aemeasurable_stop (P := P) hr (hW.zero k) (hin k)
  have hsm : ∀ k, AEMeasurable (fun x => Ray.stop V (W k) (γ x)) P := fun k => by
    obtain ⟨F, hF, h1⟩ := hF k
    exact (hF.comp_aemeasurable hγ).congr (h1.mono fun x hx => hx.symm)
  refine ⟨fun k => readSigma P fun x => Ray.stop V (W k) (γ x), monotone_nat_of_le_succ fun k => ?_,
    fun k => ?_, fun k => ?_, fun k => ?_⟩
  · intro A hA
    obtain ⟨hAm, B, hB, hAB⟩ := mem_readSigma.1 hA
    refine mem_readSigma.2 ⟨hAm, cutRay (W k) ⁻¹' B, measurable_cutRay _ hB, ?_⟩
    filter_upwards [hAB, hr] with x h1 h2
    rw [h1, mem_preimage, cutRay_eq (h2.adm_stop (hW.zero _) (hin _)).good,
      h2.stop_stop (hW.zero k) (hin _) (subset_closure.trans (hW.succ k))]
  · have hJ := hE.pres _ (hex k)
    have hprob := hJ.1.1
    have hl := law_stop hE hlaw (hex k)
    obtain ⟨M, -, hG⟩ := hJ.2.2 _ (N26_1Fin.exitStop_exit (hex k) hJ)
    refine (locS_given F hl.1 hl.2 (T := shut z (W k)) (Gν := readSigma _ _) (N30_2ReadIndependence.readSigma_le_ambient _)
      hG.1 (k := fun φ y => cis (y.2 φ)) (A := fun y => points V \ y.1.trace (y.1.exitTime (W k)))
      (fun φ _ => integrable_cis
        ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).aemeasurable)
      (fun φ _ => hG.2.2 φ) (fun φ _ => ae_of_all _ fun x => rfl)
      (isCompact_shut (hW.cpt k)) (fun _ => interior_shut (hW.zero k))
      (adm_off (hW.zero k) (hW.conn k) (hW.cpt k)) ?_ hO ?_).mono ?_
    · filter_upwards [ae_adm hJ] with y hy
      have ho : IsOpen (points V \ y.1.trace (y.1.exitTime (W k))) :=
        V.isOpen.sdiff (isClosed_trace hy _)
      refine ⟨⟨_, ho⟩, rfl, InteractingSLE.GFF.zbAdmissible_mono (fun w hw => hw.1)
        hE.data.1.2, fun w hw => ?_⟩
      have h1 := mem_shut hw
      exact ⟨h1.1, fun ht => h1.2 (hy.trace_subset (hW.zero k) le_rfl ht)⟩
    · rintro _ ⟨w, hw, rfl⟩; exact hW.sub k w hw
    · intro A hA
      obtain ⟨hAm, B, hB, hAB⟩ := mem_readSigma.1 hA
      refine ⟨hAm, _, ⟨{y | y.1 ∈ B}, mem_readSigma.2 ⟨measurable_fst hB, {q | q.2 ∈ B},
        measurable_snd hB, ?_⟩, rfl⟩, hAB⟩
      filter_upwards [ae_adm hJ] with y hy
      show y.1 ∈ B ↔ y.1.absolute (y.1.exitTime (W k)) ∈ B
      rw [hy.fixed]
  · intro A hA
    obtain ⟨hAm, B, hB, hAB⟩ := mem_readSigma.1 hA
    obtain ⟨F, hF, h1⟩ := hF k
    refine ⟨hAm, _, ⟨{q | F q.2 ∈ B}, (hF.comp measurable_snd) hB, rfl⟩, ?_⟩
    filter_upwards [hAB, h1] with x h2 h3
    rw [h2, h3]; rfl
  · simp only [addIndex_zero']
    exact (measurable_com_readSigma (hsm k)).mono (com_mono le_sup_left) le_rfl

end IGBlueprint.Lib.N25_1Fin
