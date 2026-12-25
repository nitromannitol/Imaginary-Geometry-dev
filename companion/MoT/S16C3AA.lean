import MoT.Sk16C1
import MoT.S16C2LC
import MoT.Sk15JoinA

/-!
# Piece 16.C3a, part A: Theorem 15.4 for the cone cut at one ray and crossed by the other, at almost every sample of (field, pair of rays)

`Sk16Cut.cut_by_other` gives this on *some* probability space, one for each order of the two rays. For 16.C3a both cuts are needed at the same
sample, and the property is not known to be measurable. So `crossings` gives 16.C2c on the product space of field, pair and spare chords (the
proof is that of `S16C2L.n16_C2c`), and `cut_ae` is a statement almost everywhere for `(coneField γ W).prod M` itself.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc MoT.Sk16 MoT.S16C2L
open scoped NNReal ENNReal Real Classical

namespace MoT.S16C3A

/-- **16.C2c on the product space**: the list is a function of the sample, the chords of the sample and of independent spare chords. -/
theorem crossings {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {μ : Measure Curve} [IsProbabilityMeasure μ] {M : Measure (Curve × Curve)}
    [IsProbabilityMeasure M] (h1 : M.map Prod.fst = outLaw γ W)
    (hc : Conditional M Prod.fst Prod.snd fun A ν => S28K1.ChordsIn (fun _ => A) μ ν) :
    ∃ (d : PlaneField × (Curve × Curve) → CutData) (c : (PlaneField × (Curve × Curve)) × (ℕ → Curve) → ℕ → Fin 1 → Curve),
      HasLawOn (((coneField γ W).prod M).prod (Measure.infinitePi fun _ : ℕ => μ)) (fun ω => ((d ω.1).out, c ω))
        (((((coneField γ W).prod M).prod (Measure.infinitePi fun _ : ℕ => μ)).map fun ω => (d ω.1).out).prod
          (Measure.infinitePi fun _ : ℕ => asProb (oneCurve μ))) ∧
      ∀ᵐ ω ∂((coneField γ W).prod M).prod (Measure.infinitePi fun _ : ℕ => μ), IsSlitCut γ (ω.1.1, fun _ => ω.1.2.1) (d ω.1) ∧
        ∀ m, ((d ω.1).out m).isSome → S28K1.IsCrossing ((d ω.1).piece m) ω.1.2.2 (c ω m 0) := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  obtain ⟨E, e1, -, e3, e4, e5⟩ := S08S1.exists_measurable_list γ (S08S1.ae_onceDense hk (by nlinarith [hγ.1, hγ.2]) hW)
  have : IsProbabilityMeasure (outLaw γ W) := by
    rw [← h1]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  -- the Borel set of the first curves for which the list is right
  let bad : Set Curve := {A | ¬ ∀ h : PlaneField, IsSlitCut γ (h, fun _ => A) (slitList γ h (E A))}
  let S : Set Curve := (toMeasurable (outLaw γ W) bad)ᶜ
  have hS : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hSg : ∀ A ∈ S, ∀ h : PlaneField, IsSlitCut γ (h, fun _ => A) (slitList γ h (E A)) := fun A hA =>
    by_contra fun h => hA (subset_toMeasurable _ _ h)
  have hSo : ∀ᵐ A ∂outLaw γ W, A ∈ S := by
    have h2 : outLaw γ W (toMeasurable (outLaw γ W) bad) = 0 := by rw [measure_toMeasurable]; exact e5
    exact compl_mem_ae_iff.2 h2
  let p : ℕ → Curve → Piece := fun m A => ((E A m).map Prod.snd).getD default
  let T : ℕ → Set Curve := fun m => S ∩ {A | (E A m).isSome}
  have hocc : ∀ {h : PlaneField} {A m}, (E A m).isSome → ((slitList γ h (E A)).out m).isSome := fun h => by
    show (Option.map _ _).isSome = true; simpa using h
  have H : Good p T := by
    refine ⟨fun m => hS.inter (e1 m), e3, fun m A hA => ?_, fun m m' A hA hA' hU => ?_⟩
    · obtain ⟨⟨l, f⟩, hlf⟩ := Option.isSome_iff_exists.1 (hocc (h := 0) hA.2)
      obtain ⟨l', h', c, hr, hp, -⟩ := (hSg A hA.1 0).1 m l f hlf
      obtain ⟨-, h3⟩ := S13C0.single_eq hr
      obtain ⟨-, rfl⟩ := Prod.mk.inj h3
      exact hp
    · exact (hSg A hA.1 0).2.1 m m' (hocc hA.2) (hocc hA'.2) rfl hU
  -- the crossings as Borel functions of both curves
  choose g hg hgm hgM using fun m => exists_reads H M m
  obtain ⟨K, hK, hKc⟩ := hc
  obtain ⟨κ, hκ, hκK, hM⟩ := IGBlueprint.Lib.N1_1.map_pair_eq_compProd hK
  have hM' : M = outLaw γ W ⊗ₘ κ := by
    rw [← h1, ← hM]; exact Measure.map_id.symm
  rw [h1] at hκK hKc
  have hch : ∀ᵐ A ∂outLaw γ W, S28K1.ChordsIn (fun _ => A) μ (κ A) := by
    filter_upwards [hκK, hKc] with A a b using a ▸ b
  have hread : ∀ᵐ A ∂outLaw γ W, ∀ m, A ∈ T m → ∀ᵐ B ∂κ A, S28K1.IsCrossing (p m A) B (g m (A, B)) := by
    have h2 : ∀ m, ∀ᵐ A ∂outLaw γ W, ∀ᵐ B ∂κ A, A ∈ T m → (∃! b, S28K1.IsCrossing (p m A) B b) → S28K1.IsCrossing (p m A) B (g m (A, B)) :=
      fun m => by
        have h3 := hgM m
        rw [hM'] at h3
        exact Measure.ae_ae_of_ae_compProd h3
    filter_upwards [ae_all_iff.2 h2, hch] with A a b m hm
    filter_upwards [a m, b.1] with B a1 b1 using a1 hm (b1 _ (H.piece m A hm))
  have hreadM : ∀ᵐ x ∂M, ∀ m, x.1 ∈ T m → S28K1.IsCrossing (p m x.1) x.2 (g m x) := by
    refine ae_all_iff.2 fun m => ?_
    rw [hM', Measure.ae_compProd_iff (hgm m)]
    filter_upwards [hread] with A a
    by_cases hm : A ∈ T m
    · filter_upwards [a m hm] with B b _ using b
    · exact ae_of_all _ fun B h => absurd h hm
  -- the sample
  let θ : Measure (ℕ → Curve) := Measure.infinitePi fun _ => μ
  let c : (Curve × Curve) × (ℕ → Curve) → ℕ → Curve := fun q m => if q.1.1 ∈ T m then g m q.1 else q.2 m
  have mc : Measurable c := measurable_pi_iff.2 fun m =>
    Measurable.ite ((measurable_fst.comp measurable_fst) (H.meas m)) ((hg m).comp measurable_fst) ((measurable_pi_apply m).comp measurable_snd)
  let P : Measure ((PlaneField × (Curve × Curve)) × (ℕ → Curve)) := ((coneField γ W).prod M).prod θ
  have hJ : P.map (fun ω => ((ω.1.1, ω.1.2.1), c (ω.1.2, ω.2))) = ((coneField γ W).prod (outLaw γ W)).prod θ := by
    have h2 := joint_law (coneField γ W) (outLaw γ W) κ θ mc (by
      filter_upwards [hch, hread] with A a b
      convert reads_law H a (g := fun m B => g m (A, B)) (fun m => (hg m).comp measurable_prodMk_left) b)
    rw [← hM'] at h2; exact h2
  have hP1 : P.map Prod.fst = (coneField γ W).prod M := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hP2 : P.map (fun ω => ω.1.2) = M := by
    have h2 : P.map (fun ω => ω.1.2) = (P.map Prod.fst).map Prod.snd := (Measure.map_map measurable_snd measurable_fst).symm
    rw [h2, hP1, Measure.map_snd_prod, measure_univ, one_smul]
  have mx : Measurable fun ω : (PlaneField × (Curve × Curve)) × (ℕ → Curve) => ω.1.2 := measurable_snd.comp measurable_fst
  have mu : Measurable fun ω : (PlaneField × (Curve × Curve)) × (ℕ → Curve) => (ω.1.1, ω.1.2.1) := by fun_prop
  have mv : Measurable fun ω : (PlaneField × (Curve × Curve)) × (ℕ → Curve) => c (ω.1.2, ω.2) := mc.comp (mx.prodMk measurable_snd)
  have ml : Measurable fun (η : ℕ → Curve) (m : ℕ) (_ : Fin 1) => η m :=
    measurable_pi_iff.2 fun m => measurable_pi_iff.2 fun _ => measurable_pi_apply m
  refine ⟨fun y => slitList γ y.1 (E y.2.1), fun ω m _ => c (ω.1.2, ω.2) m, ⟨?_, ?_⟩, ?_⟩
  · exact ((e4.comp mu).prodMk (ml.comp mv)).aemeasurable
  · have h2 := image_law mu mv hJ e4 ml
    rw [lift_law] at h2
    exact h2
  · have h3 : ∀ᵐ x ∂M, x.1 ∈ S := ae_of_ae_map measurable_fst.aemeasurable (by rw [h1]; exact hSo)
    have h4 : ∀ᵐ ω ∂P, ω.1.2.1 ∈ S ∧ ∀ m, ω.1.2.1 ∈ T m → S28K1.IsCrossing (p m ω.1.2.1) ω.1.2.2 (g m ω.1.2) :=
      ae_of_ae_map mx.aemeasurable (by rw [hP2]; exact h3.and hreadM)
    filter_upwards [h4] with ω hω
    refine ⟨hSg _ hω.1 _, fun m hm => ?_⟩
    have hT : ω.1.2.1 ∈ T m := ⟨hω.1, by
      have h5 : (Option.map _ (E ω.1.2.1 m)).isSome = true := hm
      simpa using h5⟩
    have h6 : c (ω.1.2, ω.2) m = g m ω.1.2 := ite_eq_left hT
    show S28K1.IsCrossing _ _ (c (ω.1.2, ω.2) m)
    rw [h6]; exact hω.2 m hT

/-- What the cut at `A`, crossed by `B`, gives at one sample: 15.4 in every bead of the cone cut at `A`. -/
structure CutBy (γ : ℝ) (h : PlaneField) (A B : Curve) (d : CutData) (c : ℕ → Fin 1 → Curve) (e : Side → CutData) : Prop where
  slit : IsSlitCut γ (h, fun _ => A) d
  cross : ∀ m, (d.out m).isSome → S28K1.IsCrossing (d.piece m) B (c m 0)
  cut : IsCut γ (attach (d.out, c)) e
  mat : Matches γ (attach (d.out, c)) e
  comps : ∀ i l g b, attach (d.out, c) i = some (l, g, b) → ∀ U, IsComp (half \ (b 0).trace) U →
    ∃ z : Side × ℕ, ((e z.1).out z.2).isSome ∧ (e z.1).idx z.2 = i ∧ ((e z.1).piece z.2).U = U
  good : ∀ m, IGBlueprint.Lib.N5_3Fin.Good (c m 0)

/-- **The cut at the first ray**, at almost every sample. -/
theorem cut_ae {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {M : Measure (Curve × Curve)} [IsProbabilityMeasure M]
    (h1 : M.map Prod.fst = outLaw γ W)
    (hc : Conditional M Prod.fst Prod.snd fun A ν => S28K1.ChordsIn (fun _ => A) (adjLaw (γ ^ 2) (W / 2 - 2) (W / 2 - 2)) ν) :
    ∀ᵐ y ∂(coneField γ W).prod M, ∃ d c e, CutBy γ y.1 y.2.1 y.2.2 d c e := by
  have hW2 : 0 < W / 2 := by positivity
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have : IsProbabilityMeasure (adjLaw (γ ^ 2) (W / 2 - 2) (W / 2 - 2)) :=
    Lib.StageLaw.isProbabilityMeasure_chordal hk (Lib.N7_1.legal_adj (by linarith) (by linarith)).1
  have := outLaw_prob hγ hW
  obtain ⟨d, c, h3, h4⟩ := crossings hγ hW h1 hc
  set P := ((coneField γ W).prod M).prod (Measure.infinitePi fun _ : ℕ => adjLaw (γ ^ 2) (W / 2 - 2) (W / 2 - 2)) with hP
  have h2 : HasLawOn P Prod.fst ((coneField γ W).prod M) := by
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    rw [hP, Measure.map_fst_prod, measure_univ, one_smul]
  have hq : HasLawOn P (fun ω => ((ω.1.1, fun _ => ω.1.2.1) : Dec ⊤ 1)) (coneSlit γ W) := by
    have m1 : Measurable fun y : PlaneField × (Curve × Curve) => ((y.1, fun _ => y.2.1) : Dec ⊤ 1) :=
      measurable_fst.prodMk (measurable_pi_iff.2 fun _ => measurable_fst.comp measurable_snd)
    refine ⟨m1.comp_aemeasurable h2.1, ?_⟩
    have e1 : (P.map fun ω => ((ω.1.1, fun _ => ω.1.2.1) : Dec ⊤ 1)) = (P.map Prod.fst).map
        fun y => ((y.1, fun _ => y.2.1) : Dec ⊤ 1) := (AEMeasurable.map_map_of_aemeasurable m1.aemeasurable h2.1).symm
    have m2 : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
    rw [e1, h2.2]
    have e2 := Measure.map_prod_map (coneField γ W) M measurable_id (m2.comp measurable_fst)
    rw [Measure.map_id, ← Measure.map_map m2 measurable_fst, h1] at e2
    exact e2.symm
  have hw : HasLawOn P (fun ω => plainBeads γ (d ω.1).out) (wedge γ (W / 2 + W / 2)) := by
    have h5 := n16_C1 hγ hW
    have h6 : ∀ᵐ ω ∂P, coneCut γ (ω.1.1, fun _ => ω.1.2.1) = plainBeads γ (d ω.1).out := by
      have h7 := (S08S1.slit_pieces hγ hW).1
      rw [← hq.2] at h7
      filter_upwards [ae_of_ae_map hq.1 h7, h4] with ω a b using a.2 _ b.1
    have h8 : AEMeasurable (coneCut γ) (P.map fun ω => ((ω.1.1, fun _ => ω.1.2.1) : Dec ⊤ 1)) := by rw [hq.2]; exact h5.1
    have h9 : AEMeasurable (fun ω => coneCut γ (ω.1.1, fun _ => ω.1.2.1)) P := h8.comp_aemeasurable hq.1
    rw [add_halves]
    refine ⟨h9.congr h6, ?_⟩
    rw [← Measure.map_congr h6, ← h5.2, ← hq.2]
    exact (AEMeasurable.map_map_of_aemeasurable h8 hq.1).symm
  have hk := (MoT.Sk15.join_15_text_kernel γ (W / 2) (W / 2) hγ hW2 hW2 P (fun ω => (d ω.1).out) c hw h3).2
  have hg : ∀ᵐ ω ∂P, ∀ m, IGBlueprint.Lib.N5_3Fin.Good (c ω m 0) := by
    have g0 : ∀ᵐ x ∂adjLaw (γ ^ 2) (W / 2 - 2) (W / 2 - 2), IGBlueprint.Lib.N5_3Fin.Good x :=
      (S12G.chord_geometry ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩ (by linarith) (by linarith)).1.mono fun x hx => ⟨hx.simple, hx.chord⟩
    have m2 : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
    have p1 : IsProbabilityMeasure (oneCurve (adjLaw (γ ^ 2) (W / 2 - 2) (W / 2 - 2))) :=
      (Measure.isProbabilityMeasure_map_iff m2.aemeasurable).2 inferInstance
    have a1 : asProb (oneCurve (adjLaw (γ ^ 2) (W / 2 - 2) (W / 2 - 2))) = oneCurve (adjLaw (γ ^ 2) (W / 2 - 2) (W / 2 - 2)) := ite_eq_left p1
    refine ae_all_iff.2 fun m => ?_
    have m3 : Measurable fun x : (ℕ → Option (ℝ × HField)) × (ℕ → Fin 1 → Curve) => x.2 m := (measurable_pi_apply m).comp measurable_snd
    have e1 : (P.map fun ω => c ω m) = oneCurve (adjLaw (γ ^ 2) (W / 2 - 2) (W / 2 - 2)) := by
      have e2 : (P.map fun ω => c ω m) = (P.map fun ω => ((d ω.1).out, c ω)).map fun x => x.2 m :=
        (AEMeasurable.map_map_of_aemeasurable m3.aemeasurable h3.1).symm
      have : IsProbabilityMeasure (P.map fun ω => (d ω.1).out) :=
        (Measure.isProbabilityMeasure_map_iff (measurable_fst.comp_aemeasurable h3.1)).2 inferInstance
      rw [e2, h3.2, show (fun x : (ℕ → Option (ℝ × HField)) × (ℕ → Fin 1 → Curve) => x.2 m) = (fun y => y m) ∘ Prod.snd from rfl,
        ← Measure.map_map (measurable_pi_apply m) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
        Measure.infinitePi_map_eval, a1]
    have e3 : (P.map fun ω => c ω m 0) = adjLaw (γ ^ 2) (W / 2 - 2) (W / 2 - 2) := by
      have e4 : (P.map fun ω => c ω m 0) = (P.map fun ω => c ω m).map fun x => x 0 :=
        (AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable (m3.comp_aemeasurable h3.1)).symm
      rw [e4, e1, oneCurve, Measure.map_map (measurable_pi_apply 0) m2]
      exact Measure.map_id
    refine ae_of_ae_map (f := fun ω => c ω m 0) ((measurable_pi_apply 0).comp_aemeasurable (m3.comp_aemeasurable h3.1)) ?_
    rw [e3]; exact g0
  have h5 : ∀ᵐ ω ∂P, ∃ d c e, CutBy γ ω.1.1 ω.1.2.1 ω.1.2.2 d c e := by
    filter_upwards [h4, hk, hg] with ω a b g
    obtain ⟨e, he⟩ := b.1
    exact ⟨_, _, e, a.1, a.2, he, (b.2 e he).1, fun i l g b' h U hU => ((b.2 e he).2 i l g b' h U hU).exists, g⟩
  filter_upwards [Measure.ae_ae_of_ae_prod h5] with y hy
  exact hy.exists.choose_spec

end MoT.S16C3A
