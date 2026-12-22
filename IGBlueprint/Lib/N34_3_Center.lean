import IGBlueprint.S34CellsData
import IGBlueprint.Lib.PlaneTurn
import IGBlueprint.Lib.N29_1AlignmentOrbit
import IGBlueprint.Lib.N29_1Dyadic
import IGBlueprint.Lib.N28_3ReplicaFamily
import IGBlueprint.Lib.N27_4TwoSlitMarkov
import IGBlueprint.Lib.N26_1Posterior
import IGBlueprint.Lib.N34_3_Parameters

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

variable {Ω : Type} [MeasurableSpace Ω]

theorem moveField_zero_zero (H : PlaneField) : moveField ⊤ 0 0 H = H := by
  have h1 : PullAdd (fun w => w + 0) (fun _ => (0 : ℝ)) H (moveField ⊤ 0 0 H) :=
    Classical.epsilon_spec ⟨_, PlaneTurn.pullAdd_translate_spec 0 0 H⟩
  have h2 : PullAdd (fun w => w + 0) (fun _ => (0 : ℝ)) H H := by
    intro φ
    refine ⟨φ, ?_, fun w _ => ?_, ?_⟩
    · intro y _
      refine ⟨y, ?_, add_zero y⟩
      show y ∈ ((⊤ : Window) : Set ℂ)
      rw [N24_5.coe_top_window]; exact mem_univ _
    · simp
    · simp
  exact PlaneTurn.pullAdd_translate_unique 0 h1 h2

theorem moveField_zero_eq_shift (c : ℝ) (H : PlaneField) : moveField ⊤ 0 c H = shift H c := by
  have h := PlaneTurn.moveField_add 0 0 c H
  rwa [zero_add, moveField_zero_zero] at h

/-- Translating after adding a constant is translating with that constant. -/
theorem moveField_zero_shift (z : ℂ) (d : ℝ) (H : PlaneField) :
    moveField ⊤ z 0 (shift H d) = moveField ⊤ z d H := by
  have h1 : PullAdd (fun w => w + z) (fun _ => (0 : ℝ)) (shift H d)
      (moveField ⊤ z 0 (shift H d)) :=
    Classical.epsilon_spec ⟨_, PlaneTurn.pullAdd_translate_spec z 0 (shift H d)⟩
  have h2 : PullAdd (fun w => w + z) (fun _ => d) H (moveField ⊤ z d H) :=
    Classical.epsilon_spec ⟨_, PlaneTurn.pullAdd_translate_spec z d H⟩
  have h3 : PullAdd (fun w => w + z) (fun _ => d) H (moveField ⊤ z 0 (shift H d)) := by
    intro φ
    obtain ⟨ψ, hψs, hψ, he⟩ := h1 φ
    refine ⟨ψ, hψs, hψ, ?_⟩
    have hmass : mass ψ = mass φ := by
      have hpt : ∀ w, ψ (w + z) = φ w := fun w => by
        have hw : w ∈ points (⊤ : Window) := by
          show w ∈ ((⊤ : Window) : Set ℂ)
          rw [N24_5.coe_top_window]; exact mem_univ _
        have := hψ w hw
        rwa [PlaneTurn.deriv_translate, norm_one, one_pow, mul_one] at this
      unfold mass
      rw [← integral_add_right_eq_self (fun v => ψ v) z]
      exact integral_congr_ae (ae_of_all _ hpt)
    rw [he, N25_2Pin.shift_apply, hmass]
    simp [mass, integral_const_mul]
  exact PlaneTurn.pullAdd_translate_unique z h3 h2

theorem reduceField_shift_int (r : ℝ) (H : PlaneField) (n : ℤ) :
    reduceField r (shift H ((n : ℝ) * r)) = reduceField r H :=
  Quot.sound ⟨-n, by
    rw [N25_2Pin.shift_shift]
    push_cast
    rw [show (n : ℝ) * r + -(n : ℝ) * r = 0 by ring, N25_2Pin.shift_zero]⟩

theorem atClock_addIndex (a : Ray) (j : ℤ) :
    Ray.atClock ⊤ (Ray.addIndex a j) 0 = (Ray.atClock ⊤ a 0).addIndex j := rfl

theorem groundIndex_addIndex (a : Ray) (j : ℤ) :
    Ray.groundIndex (Ray.addIndex a j) = Ray.groundIndex a - j := by
  unfold Ray.groundIndex
  rw [atClock_addIndex, N26_1.index_addIndex]
  ring

theorem ray_addIndex_addIndex (a : Ray) (i j : ℤ) :
    Ray.addIndex (Ray.addIndex a i) j = Ray.addIndex a (i + j) := by
  funext n
  exact PlaneTurn.addIndex_addIndex (a n) i j

/-- A ray sample recentred at the origin, read through the canonical representative of the
translated field. The reader is a Borel function of the reduced representative. -/
theorem recenter {p : Seed} (hp : p.good) {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F)
    {P : Measure Ω} [IsProbabilityMeasure P] {z : ℂ} {θ : ℝ} {h : Ω → PlaneField} {γ : Ω → Ray}
    (hs : RaySample (.plane p.r) p P z θ h γ) (J : Ω → ℤ) (H : Ω → PlaneField)
    (hHJ : ∀ x, H x = shift (moveField ⊤ z 0 (h x)) ((J x : ℝ) * p.r))
    (hQ : AEMeasurable (fun x => reduceField p.r (H x)) P)
    (hQlaw : P.map (fun x => reduceField p.r (H x)) = wpField p.r)
    (hHrep : ∀ x, (reduceField p.r (H x)).rep = H x) :
    RaySample (.plane p.r) p P 0 θ H (fun x => Ray.addIndex (γ x) (J x)) ∧
    ∃ S : WPField p.r → Ray, Measurable S ∧
      ∀ᵐ x ∂P, Ray.addIndex (γ x) (J x) = S (reduceField p.r (H x)) := by
  have hr := N21_2.seed_r_pos hp
  obtain ⟨_, _, hrest⟩ := hs
  have hU : (Background.plane p.r).U = ⊤ := rfl
  simp only [hU, ite_true] at hrest
  obtain ⟨e, hlaw, hae⟩ := hrest
  set c : ℝ := θ * p.σ with hc
  -- the two fields differ by a whole number of periods
  have hmove : ∀ x, shift (H x) c = shift (moveField ⊤ z c (h x)) ((J x : ℝ) * p.r) := by
    intro x
    have h1 := PlaneTurn.moveField_add z 0 c (h x)
    rw [zero_add] at h1
    rw [h1, hHJ x, N25_2Pin.shift_shift, N25_2Pin.shift_shift, add_comm]
  have hY : ∀ x, reduceField p.r (shift (H x) c) = reduceField p.r (moveField ⊤ z c (h x)) :=
    fun x => by rw [hmove x, reduceField_shift_int]
  have hE := N24_5.isEntrance hp
  have hJ : IsEntrance p (entrance p) := hE
  have hcan : ∀ᵐ x ∂P, reciprocalDisk ((e x).trace 0) 0 ((e x).inv 0) := by
    have h1 : ∀ᵐ y ∂(entrance p), reciprocalDisk (y.1.trace 0) 0 (y.1.inv 0) :=
      hJ.2.2.1.mono fun y hy => PlaneTurn.reciprocalDisk_of_canonical hy 0
    rw [← hlaw.2] at h1
    exact ae_of_ae_map hlaw.1 h1
  have hFe : ∀ᵐ x ∂P, F (reduceField p.r (moveField ⊤ z c (h x))) = e x := by
    have h1 := hF.2
    rw [← hlaw.2] at h1
    exact ae_of_ae_map hlaw.1 h1
  have hFlaw : (wpField p.r).map F = p.rayLaw := by
    rw [← N24_5.map_snd_entrance hp, Measure.map_map hF.1 measurable_snd,
      ← N24_5.map_fst_entrance hp]
    exact Measure.map_congr hF.2
  have hraise := N29_1.measurable_modField_raise hr c
  have hgood : ∀ᵐ Z ∂(wpField p.r), (F (Z.raise c)).generated ∧ Continuous (F (Z.raise c)).X := by
    have h1 : ∀ᵐ a ∂((wpField p.r).map (F ∘ fun Z => Z.raise c)),
        a.generated ∧ Continuous a.X := by
      rw [← Measure.map_map hF.1 hraise, N29_1.wpField_map_raise hp, hFlaw]
      exact (N24_5.planeLaw_rayLaw hp).2.1.mono fun a ha => ⟨ha.1, ha.2.1⟩
    exact ae_of_ae_map (hF.1.comp hraise).aemeasurable h1
  have hshift : Measurable (fun g : PlaneField => shift g c) := N25_2.measurable_add_fld _
  obtain ⟨S, hS, hsel⟩ := N29_2.exists_measurable_alignedSequence (P := wpField p.r) hp
    (fun Z => F (Z.raise c)) (fun Z => shift Z.rep c) (hF.1.comp hraise)
    (hshift.comp (N21_2.measurable_rep hr)) hgood
  have hmain : ∀ᵐ x ∂P, ∃ i : ℤ, ((e x).addIndex i).aligned p (shift (H x) c) ∧
      Ray.addIndex (γ x) (J x) = ((e x).addIndex i).sequence := by
    filter_upwards [hae, hcan] with x ⟨i, hal, hseq⟩ hx
    refine ⟨i + J x, ?_, ?_⟩
    · rw [hmove x]
      exact N29_1.aligned_add_int hx hal (J x)
    · rw [hseq, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
  have hsel' : ∀ᵐ x ∂P, ∀ j : ℤ,
      ((F ((reduceField p.r (H x)).raise c)).addIndex j).aligned p
        (shift (reduceField p.r (H x)).rep c) →
      S (reduceField p.r (H x)) = ((F ((reduceField p.r (H x)).raise c)).addIndex j).sequence := by
    rw [← hQlaw] at hsel
    exact ae_of_ae_map hQ hsel
  have hread : ∀ᵐ x ∂P, Ray.addIndex (γ x) (J x) = S (reduceField p.r (H x)) := by
    filter_upwards [hmain, hsel', hFe] with x ⟨i, hal, hseq⟩ hS' hF'
    have he : F ((reduceField p.r (H x)).raise c) = e x := by
      rw [N29_1.modField_raise_reduce hr, hY x, hF']
    have h2 := hS' i (by rw [he, hHrep x]; exact hal)
    rw [he] at h2
    rw [hseq, h2]
  have hγm : AEMeasurable (fun x => Ray.addIndex (γ x) (J x)) P :=
    (hS.comp_aemeasurable hQ).congr (hread.mono fun x hx => hx.symm)
  refine ⟨?_, S, hS, hread⟩
  have h0 : (0 : ℂ) ∈ points (⊤ : Window) := by
    show (0 : ℂ) ∈ ((⊤ : Window) : Set ℂ)
    rw [N24_5.coe_top_window]; exact mem_univ _
  refine ⟨h0, hγm, ?_⟩
  simp only [hU, ite_true, ← hc]
  refine ⟨e, ?_, ?_⟩
  · have hfun : (fun x => (e x, reduceField p.r (moveField ⊤ 0 c (H x)))) =
        fun x => (e x, reduceField p.r (moveField ⊤ z c (h x))) := by
      funext x
      rw [moveField_zero_eq_shift, hY x]
    exact hfun ▸ hlaw
  · filter_upwards [hmain] with x ⟨i, hal, hseq⟩
    refine ⟨i, ?_, hseq⟩
    have h1 : moveField ⊤ 0 c (H x) = shift (H x) c := moveField_zero_eq_shift c (H x)
    exact h1.symm ▸ hal

theorem independentOver_of_ae_comp {Y ι X : Type} [MeasurableSpace Y] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → Y} (hH : AEMeasurable H P)
    {G : Y → ι → X} (hG : Measurable G) {Z : Ω → ι → X} (hZ : Z =ᵐ[P] G ∘ H) :
    IndependentOver P H Z := by
  refine ⟨fun y => Measure.dirac (G y), ?_, ae_of_all _ fun y => N27_4.iIndepFun_dirac (G y)⟩
  refine ⟨hH, (hG.comp_aemeasurable hH).congr hZ.symm, (Measure.measurable_dirac.comp hG).aemeasurable,
    ae_of_all _ fun _ => Measure.dirac.isProbabilityMeasure, fun A B hA hB => ?_⟩
  have hHm := hH
  have hZm : AEMeasurable Z P := (hG.comp_aemeasurable hH).congr hZ.symm
  have hmk : P {ω | H ω ∈ A ∧ Z ω ∈ B} = P (hH.mk H ⁻¹' (A ∩ G ⁻¹' B)) := by
    refine measure_congr ?_
    filter_upwards [hH.ae_eq_mk, hZ] with ω h1 h2
    change (H ω ∈ A ∧ Z ω ∈ B) = (hH.mk H ω ∈ A ∧ G (hH.mk H ω) ∈ B)
    rw [← h1, h2]
    rfl
  have hr : (∫⁻ ω in H ⁻¹' A, Measure.dirac (G (H ω)) B ∂P) =
      ∫⁻ ω in hH.mk H ⁻¹' A, (hH.mk H ⁻¹' (G ⁻¹' B)).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
    have hset : (H ⁻¹' A : Set Ω) =ᵐ[P] (hH.mk H ⁻¹' A : Set Ω) := by
      filter_upwards [hH.ae_eq_mk] with ω h1
      change (H ω ∈ A) = (hH.mk H ω ∈ A)
      rw [← h1]
    rw [Measure.restrict_congr_set hset]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hH.ae_eq_mk] with ω h1
    rw [Measure.dirac_apply' _ hB, h1]
    rfl
  have hBm : MeasurableSet (hH.mk H ⁻¹' (G ⁻¹' B)) := hH.measurable_mk (hG hB)
  rw [hmk, hr, lintegral_indicator hBm, Measure.restrict_restrict hBm, setLIntegral_one,
    Set.inter_comm, ← preimage_inter]

/-- Card 34.3/02: both wall rays recentred at the origin over one translated field. -/
theorem Center (k : ℝ) (P : Measure Ω)
    (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : ∀ (k α β : ℝ), flowing k → -chi k < α →
      let p := Seed.flow k α β
      p.good ∧ p.r = fullTurn*(chi k+α) ∧ PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
      ∀ U m, properData U m → ProperGraph p U m ∧
        ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U)
    (hk : 0 < k) (hu : k ≤ 2) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    let p := Seed.flow k 0 0
    ∃ H : Ω → PlaneField, ∃ γ : Ω → Fin 2 → Ray,
      conicPair p P ![π/2,3*π/2] H γ ∧
      ∀ᵐ x ∂P, (γ x 0).ground = (L x).ground ∧
        (γ x 0).companion (γ x 1) = ((L x).companion (R x)).addIndex 1 ∧
        (γ x 0).groundField p (H x) = moveField ⊤ z 0 (wallSection k L h x) := by
  intro p
  haveI := hp
  obtain ⟨hflow, hchi, hper, _⟩ := Parameters k hk hu
  have hgood : p.good := PlaneTurn.flow_good hflow
  have hrpos : 0 < p.r := N21_2.seed_r_pos hgood
  have hperp : p.r = period k := hper
  have hF : ∃ F, PlaneVersion p F := by
    refine (h28_3 k 0 0 hflow ?_).2.2.2.1
    linarith
  obtain ⟨F, hF⟩ := hF
  have hsl : RaySample (.plane p.r) p P z (π/2) h L := by
    rw [hperp]; exact hl.2.2
  have hsr : RaySample (.plane p.r) p P z (-π/2) h R := by
    rw [hperp]; exact hr.2.2
  have hA : PlaneTurn.AlignTurn p := PlaneTurn.alignTurn p hgood
  have hsr' : RaySample (.plane p.r) p P z (-π/2 + 2*π) h (fun x => Ray.addIndex (R x) 1) := by
    rw [hperp] at hsr ⊢
    exact PlaneTurn.raySample_turn hk hA hsr
  -- the translated field and its canonical representative
  let H₀ : Ω → PlaneField := fun x => moveField ⊤ z 0 (h x)
  let J : Ω → ℤ := fun x => -⌊(H₀ x) (unitTest ⊤) / p.r⌋
  let H : Ω → PlaneField := fun x => N21_2.canon p.r (H₀ x)
  have hHJ : ∀ x, H x = shift (moveField ⊤ z 0 (h x)) ((J x : ℝ) * p.r) := fun x => rfl
  have hHrep : ∀ x, (reduceField p.r (H x)).rep = H x := by
    intro x
    have e1 : reduceField p.r (H x) = reduceField p.r (H₀ x) := by
      rw [hHJ x, reduceField_shift_int]
    rw [e1, N21_2.rep_reduce hrpos]
  have hhm : AEMeasurable h P := by
    have h1 := hl.2.1
    exact h1.1
  set c : ℝ := π/2 * p.σ with hc
  have hsl' := hsl.2.2
  have hU : (Background.plane p.r).U = ⊤ := rfl
  simp only [hU, ite_true, ← hc] at hsl'
  obtain ⟨e, hlaw, -⟩ := hsl'
  let Y : Ω → WPField p.r := fun x => reduceField p.r (moveField ⊤ z c (h x))
  have hYm : AEMeasurable Y P := hlaw.1.snd
  have hYlaw : P.map Y = wpField p.r := by
    have h1 : (P.map (fun x => (e x, Y x))).map Prod.snd = P.map Y :=
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hlaw.1
    rw [← h1, show P.map (fun x => (e x, Y x)) = entrance p from hlaw.2,
      N24_5.map_snd_entrance hgood]
  have hQY : ∀ x, reduceField p.r (H x) = (Y x).raise (-c) := by
    intro x
    change _ = (reduceField p.r (moveField ⊤ z c (h x))).raise (-c)
    rw [N29_1.modField_raise_reduce hrpos, hHJ x, reduceField_shift_int]
    have h1 := PlaneTurn.moveField_add z 0 c (h x)
    rw [zero_add] at h1
    rw [h1, N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]
  have hraise := N29_1.measurable_modField_raise hrpos (-c)
  have hQ : AEMeasurable (fun x => reduceField p.r (H x)) P :=
    (hraise.comp_aemeasurable hYm).congr (ae_of_all _ fun x => (hQY x).symm)
  have hQlaw : P.map (fun x => reduceField p.r (H x)) = wpField p.r := by
    rw [show (fun x => reduceField p.r (H x)) = (fun Z : WPField p.r => Z.raise (-c)) ∘ Y from
      funext hQY, ← AEMeasurable.map_map_of_aemeasurable hraise.aemeasurable hYm, hYlaw,
      N29_1.wpField_map_raise hgood]
  have hHm : AEMeasurable H P :=
    ((N21_2.measurable_rep hrpos).comp_aemeasurable hQ).congr (ae_of_all _ hHrep)
  have hHlaw : HasLawOn P H (Background.plane p.r).law := by
    refine ⟨hHm, ?_⟩
    rw [N28_3.plane_background_law hgood, ← hQlaw,
      AEMeasurable.map_map_of_aemeasurable (N21_2.measurable_rep hrpos).aemeasurable hQ]
    exact Measure.map_congr (ae_of_all _ fun x => (hHrep x).symm)
  obtain ⟨h0, S0, hS0, hread0⟩ := recenter hgood hF hsl J H hHJ hQ hQlaw hHrep
  obtain ⟨h1, S1, hS1, hread1⟩ := recenter hgood hF hsr' J H hHJ hQ hQlaw hHrep
  let γ : Ω → Fin 2 → Ray := fun x =>
    ![Ray.addIndex (L x) (J x), Ray.addIndex (Ray.addIndex (R x) 1) (J x)]
  have hfits : (Background.plane p.r).fits p := by
    refine ⟨Or.inr ⟨rfl, rfl, hrpos⟩, ?_, fun _ => rfl⟩
    change IsConnected (univ : Set ℂ)
    exact isConnected_univ
  have hind : IndependentOver P H γ := by
    have hG : Measurable (fun g : PlaneField =>
        ![S0 (reduceField p.r g), S1 (reduceField p.r g)]) := by
      refine measurable_pi_iff.2 fun i => ?_
      fin_cases i
      · exact hS0.comp (N21_2.measurable_reduce _)
      · exact hS1.comp (N21_2.measurable_reduce _)
    refine independentOver_of_ae_comp hHm hG ?_
    filter_upwards [hread0, hread1] with x a b
    change ![_, _] = ![_, _]
    rw [a, b]
  refine ⟨H, γ, ⟨hfits, hp, hHlaw, ?_, hind⟩, ae_of_all _ fun x => ?_⟩
  · rw [Fin.forall_fin_two]
    refine ⟨h0, ?_⟩
    have e3 : (3 * π / 2 : ℝ) = -π/2 + 2*π := by ring
    change RaySample (.plane p.r) p P 0 (3*π/2) H
      (fun x => Ray.addIndex (Ray.addIndex (R x) 1) (J x))
    rw [e3]
    exact h1
  · have hg : Ray.groundIndex (γ x 0) = Ray.groundIndex (L x) - J x := groundIndex_addIndex _ _
    refine ⟨?_, ?_, ?_⟩
    · unfold Ray.ground
      rw [hg]
      change Ray.addIndex (Ray.addIndex (L x) (J x)) _ = _
      rw [ray_addIndex_addIndex]
      congr 1
      ring
    · unfold Ray.companion
      rw [hg]
      change Ray.addIndex (Ray.addIndex (Ray.addIndex (R x) 1) (J x)) _ = _
      rw [ray_addIndex_addIndex, ray_addIndex_addIndex, ray_addIndex_addIndex]
      congr 1
      ring
    · have hw : wallSection k L h x = shift (h x) ((Ray.groundIndex (L x) : ℝ) * p.r) := rfl
      unfold Ray.groundField
      rw [hg, hw, moveField_zero_shift, hHJ x, N25_2Pin.shift_shift]
      have h2 := PlaneTurn.moveField_add z 0 ((Ray.groundIndex (L x) : ℝ) * p.r) (h x)
      rw [zero_add] at h2
      rw [h2]
      congr 1
      push_cast
      ring

end IGBlueprint.Lib.N34_3
