import IGBlueprint.Lib.N32_3FinDefs
import IGBlueprint.Lib.N32_2Closed
import IGBlueprint.Lib.N30_2FinA2
import IGBlueprint.Lib.N30_4FinRel
import IGBlueprint.Lib.N30_4FinJoiD
import IGBlueprint.Lib.N30_5FinMkBase

/-!
# Node 32.3: general facts for the assembly

`recovers_inj`: a variable which is determined outside a null set is read (Lusin). `condExp_pull`: conditional expectations pass to
the space of a sample. `full_of_realizes`: the frozen `Contour.realizes` gives the working form `Full` of node 32.2. `good`: almost
surely the contour of the field passes through a given point and the dyadic points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full Thru zero_mem_dy)
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N22_1Fin (StdAe)

section Read

variable {Ω C Y B X : Type} [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSpace Y] [MeasurableSpace X] {P : Measure Ω}

/-- **A variable which is determined by another one outside a null set is read from it.** The values have a standard code. -/
theorem recovers_inj [StandardBorelSpace C] [Nonempty Y] {S : Type} [MeasurableSpace S] [StandardBorelSpace S] {a : Y → S}
    {b : S → Y} (ha : Measurable a) (hb : Measurable b) (hba : ∀ y, b (a y) = y) [IsFiniteMeasure P] (hP : StdAe P)
    {F : Ω → C} (hF : AEMeasurable F P) {G : Ω → Y} (hG : AEMeasurable G P) {D : Set Ω} (hD : ∀ᵐ x ∂P, x ∈ D)
    (h : ∀ x ∈ D, ∀ y ∈ D, F x = F y → G x = G y) : Recovers P F G := by
  obtain ⟨g, hg, hge⟩ := N26_1Fin.inj_factor hP hF hG ha hb (ae_of_all _ fun _ => hba _) hD h
  exact ⟨hF, g, hg, hge.mono fun _ h => h.symm⟩

theorem recovers_std [StandardBorelSpace C] [StandardBorelSpace Y] [Nonempty Y] [IsFiniteMeasure P] (hP : StdAe P)
    {F : Ω → C} (hF : AEMeasurable F P) {G : Ω → Y} (hG : AEMeasurable G P) {D : Set Ω} (hD : ∀ᵐ x ∂P, x ∈ D)
    (h : ∀ x ∈ D, ∀ y ∈ D, F x = F y → G x = G y) : Recovers P F G :=
  recovers_inj measurable_id measurable_id (fun _ => rfl) hP hF hG hD h

theorem Reads.recovers [Nonempty Y] {S' : Type} [MeasurableSpace S'] [StandardBorelSpace S'] {a : Y → S'}
    {b : S' → Y} (ha : Measurable a) (hb : Measurable b) (hba : ∀ y, b (a y) = y) [IsFiniteMeasure P] (hP : StdAe P)
    {Q : Ω → X} {G : Ω → B} (hQ : Reads P Q G) {f : Ω → Y} (hf : AEMeasurable f P) {D : Set Ω} (hD : ∀ᵐ x ∂P, x ∈ D)
    (h : ∀ x ∈ D, ∀ y ∈ D, G x = G y → f x = f y) : Recovers P Q f := by
  obtain ⟨S, _, _, g, D', hg, hD', hgD⟩ := hQ
  have hgm : AEMeasurable g P := by
    obtain ⟨hQm, a, ha, hae⟩ := hg
    exact (ha.comp_aemeasurable hQm).congr hae
  exact N30_4Fin.Recovers.trans hg (recovers_inj ha hb hba hP hgm hf (D := D ∩ D') (hD.and hD') fun x hx y hy hxy =>
    h x hx.1 y hy.1 (hgD x hx.2 y hy.2 hxy))

/-- An event is known if its indicator is read. -/
theorem known_iff_recovers [IsFiniteMeasure P] {Q : Ω → X} (hQ : AEMeasurable Q P) {E : Set Ω} [DecidablePred (· ∈ E)] :
    Known P (readSigma P Q) E ↔ Recovers P Q fun x => decide (x ∈ E) := by
  constructor
  · rintro ⟨B, hB, hE⟩
    obtain ⟨-, C, hC, h⟩ := N22_1Fin.mem_readSigma.1 hB
    classical
    refine ⟨hQ, fun y => decide (y ∈ C), measurable_to_bool (by
      have : (fun y => decide (y ∈ C)) ⁻¹' {true} = C := by ext y; simp
      rw [this]; exact hC), ?_⟩
    filter_upwards [hE, h] with x h1 h2
    exact decide_eq_decide.2 (h2.symm.trans h1.symm)
  · rintro h
    have h1 := (N30_5Fin.known_of_recovers h).2 {true} (measurableSet_singleton _)
    have e : (fun x => decide (x ∈ E)) ⁻¹' {true} = E := by ext x; simp
    rwa [e] at h1

theorem recovers_ae {f g : Ω → X} {G : Ω → Y} {G' : Ω → Y} (h : Recovers P f G) (h1 : f =ᵐ[P] g) (h2 : G =ᵐ[P] G') :
    Recovers P g G' := by
  obtain ⟨hf, a, ha, hae⟩ := h
  refine ⟨hf.congr h1, a, ha, ?_⟩
  filter_upwards [hae, h1, h2] with x a b c
  rw [← b, ← c]; exact a

/-- Conditional expectations on the space of a sample. -/
theorem condExp_pull {J : Measure Y} {Φ : Ω → Y} [IsFiniteMeasure P] (hΦ : AEMeasurable Φ P) (hJ : P.map Φ = J)
    {F : Y → X} (hF : AEMeasurable F J) {f : Y → ℂ} (hfi : Integrable f J) :
    (fun x => J[f | readSigma J F] (Φ x)) =ᵐ[P] P[fun x => f (Φ x) | readSigma P fun x => F (Φ x)] := by
  subst hJ
  set J := P.map Φ with hJ
  set v : Y → ℂ := J[f | readSigma J F]
  have hvm : StronglyMeasurable[readSigma J F] v := stronglyMeasurable_condExp
  have hvi : Integrable v J := integrable_condExp
  have hle := N42_1Fin.readSigma_le (P := P) fun x => F (Φ x)
  have hleJ := N42_1Fin.readSigma_le (P := J) F
  have hi1 : Integrable (fun x => f (Φ x)) P := (integrable_map_measure hfi.1 hΦ).1 hfi
  have hi2 : Integrable (fun x => v (Φ x)) P := (integrable_map_measure hvi.1 hΦ).1 hvi
  refine ae_eq_condExp_of_forall_setIntegral_eq hle hi1 (fun s _ _ => hi2.integrableOn) ?_ ?_
  · intro s hs _
    obtain ⟨-, C, hC, h3⟩ := N22_1Fin.mem_readSigma.1 hs
    set C' : Set Y := toMeasurable J (F ⁻¹' C)
    have hC'm : MeasurableSet C' := measurableSet_toMeasurable _ _
    have hC' : ∀ᵐ y ∂J, y ∈ C' ↔ F y ∈ C := by
      have h5 : NullMeasurableSet (F ⁻¹' C) J := hF.nullMeasurableSet_preimage hC
      filter_upwards [h5.toMeasurable_ae_eq] with y hy
      exact iff_of_eq hy
    have hC'r : MeasurableSet[readSigma J F] C' := N22_1Fin.mem_readSigma.2 ⟨hC'm, C, hC, hC'⟩
    have h4 : s =ᵐ[P] Φ ⁻¹' C' := by
      filter_upwards [h3, ae_of_ae_map hΦ hC'] with x h5 h6
      exact propext (h5.trans h6.symm)
    rw [setIntegral_congr_set h4, setIntegral_congr_set h4]
    have e1 : ∫ x in Φ ⁻¹' C', v (Φ x) ∂P = ∫ y in C', v y ∂J := by
      rw [setIntegral_map hC'm hvi.1 hΦ]
    have e2 : ∫ x in Φ ⁻¹' C', f (Φ x) ∂P = ∫ y in C', f y ∂J := by
      rw [setIntegral_map hC'm hfi.1 hΦ]
    rw [e1, e2]
    exact setIntegral_condExp hleJ hfi hC'r
  · refine ⟨fun x => v (hΦ.mk Φ x), hvm.comp_measurable (N27_3K1.measurable_pull hΦ rfl), ?_⟩
    filter_upwards [hΦ.ae_eq_mk] with x hx
    show v _ = v _
    rw [hx]

end Read

section Good

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ}

/-- **The working form of the contour** from the frozen one. -/
theorem full_of_realizes {c : Contour} {z : ℕ → ℂ} {L R : ℕ → Ray} {J J' : ℕ → ℤ} (W : World k e e' S)
    (hz : distinctDense z) (hrS : range z = S) (hL : ∀ i, L i = ((e (z i)).addIndex (J i)).sequence)
    (hR : ∀ i, R i = ((e' (z i)).addIndex (J' i)).sequence) (h : c.realizes k z L R) : Full e e' S c c.through := by
  have hm : ∀ i, z i ∈ S := fun i => hrS ▸ mem_range_self i
  unfold Contour.realizes at h
  rw [leftOrder_eq shiftStep W hz.2 hrS.subset hL] at h
  obtain ⟨h1, h2, ⟨⟨hc, T, hTd, -, hTl, hTv⟩, -⟩, h4, h5⟩ := h
  have hT : ∀ i, T i = c.through (z i) := fun i => by
    have : T i ∈ c.η ⁻¹' {z i} := hTv i
    rw [h4 i] at this
    exact this
  refine ⟨⟨hc, ?_, ?_, ?_⟩, h1, h2, ?_, ?_⟩
  · have : c.through '' S = range T := by
      rw [← hrS, ← range_comp]
      exact congrArg range (funext fun i => (hT i).symm)
    rw [this]; exact hTd
  · rw [← hrS]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [← hT, ← hT]; exact hTl i j
  · rw [← hrS]
    rintro _ ⟨i, rfl⟩
    rw [← hT]; exact hTv i
  · rw [← hrS]
    rintro _ ⟨i, rfl⟩ t ht
    have : t ∈ c.η ⁻¹' {z i} := ht
    rw [h4 i] at this
    exact this
  · rw [← hrS]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    have h6 := h5 i j hij
    have hw : walkAround z L R i j = wlk e e' (z i) (z j) := by
      unfold walkAround treeJoin branches planeBranch wlk
      rw [hL i, hL j, hR i, hR j, (W.nL _ (hm i)).limitPath, (W.nL _ (hm j)).limitPath, (W.nR _ (hm i)).limitPath,
        (W.nR _ (hm j)).limitPath]
    unfold Contour.markedImage Contour.interval at h6
    rw [hw] at h6
    exact h6

/-- The seeds: a given point and the dyadic points. -/
def seeds (z : ℂ) : Set ℂ := insert z (dyadicSeeds ⊤)

theorem seeds_countable (z : ℂ) : (seeds z).Countable := N31_2Fin.dy_countable.insert z

theorem dy_sub (z : ℂ) : dyadicSeeds ⊤ ⊆ seeds z := subset_insert _ _

theorem exists_list (z : ℂ) : ∃ q : ℕ → ℂ, distinctDense q ∧ range q = seeds z := by
  obtain ⟨q₀, hq₀, hr₀⟩ := N31_7Fin.exists_enum_inj
  have hi : (seeds z).Infinite := by
    refine Set.Infinite.mono (dy_sub z) ?_
    show (N31_2Fin.dy).Infinite
    rw [← hr₀]; exact infinite_range_of_injective hq₀
  have := (seeds_countable z).to_subtype
  have := hi.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := seeds z)
  have hr : range (fun n => (e n : ℂ)) = seeds z := by
    rw [show (fun n => (e n : ℂ)) = Subtype.val ∘ e from rfl, e.surjective.range_comp, Subtype.range_coe]
  refine ⟨fun n => e n, ⟨?_, Subtype.val_injective.comp e.injective⟩, hr⟩
  show Dense (range fun n => (e n : ℂ))
  rw [hr]; exact dense_dy.mono (dy_sub z)

variable {F : WPField (sd k).r → PlaneRay}

/-- The contour of a field. -/
def ctr (k : ℝ) (h : PlaneField) : Contour := planeContour k (reduceField (period k) h)

theorem measurable_ctr (hk : flowing k) : Measurable (ctr k) :=
  (N32_2Fin.n32_2 k hk).1.1.comp (N21_2.measurable_reduce _)

/-- **Almost surely the contour of the field passes through the seeds**, with all properties of node 32.2. -/
theorem good_ctr (hk : flowing k) (hF : PlaneVersion (sd k) F) (z : ℂ) : ∀ᵐ h ∂plaw (sd k),
    World k (rays F (π / 2) h) (rays F (-π / 2) h) (seeds z) ∧
      Full (rays F (π / 2) h) (rays F (-π / 2) h) (seeds z) (ctr k h) (ctr k h).through := by
  obtain ⟨q, hq, hr⟩ := exists_list z
  choose L _ hL hL' using fun i => exists_ray_sample hk hF (π / 2) (q i)
  choose R _ hR hR' using fun i => exists_ray_sample hk hF (-π / 2) (q i)
  have fam : ∀ (θ : ℝ) (A : ℕ → PlaneField → Ray), (∀ i, RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) (q i) θ id (A i)) →
      planeSamples k θ (plaw (sd k)) q id fun h i => A i h := fun θ A hA => by
    have : SameField (.plane (sd k).r) k (plaw (sd k)) q (fun _ => θ) id fun h i => A i h :=
      ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, hA⟩
    rw [sd_r hk] at this
    exact this
  filter_upwards [worldStep hk hF (seeds z) (seeds_countable z), ae_all_iff.2 hL', ae_all_iff.2 hR',
    (N32_2Fin.n32_2 k hk).1.2 (plaw (sd k)) q id (fun h i => L i h) (fun h i => R i h) ⟨hq, fam _ L hL, fam _ R hR⟩]
    with h W eL eR hc
  choose J hJ using eL
  choose J' hJ' using eR
  exact ⟨W, full_of_realizes W hq hr hJ hJ' hc⟩

end Good

end IGBlueprint.Lib.N32_3Fin
