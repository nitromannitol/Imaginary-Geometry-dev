import IGBlueprint.Lib.N30_5FinMixOut
import IGBlueprint.Lib.N30_4FinCurObs
import IGBlueprint.Lib.N30_5FinMkCovB
import IGBlueprint.Lib.N29_8PlaneGreen

/-!
# Node 30.5, `Dec`: the characters of the field given the codes

`char_on`: a Green conditional law on an event gives the characters in the fibres on this event. `chr_a`: the characters given the
codes of the rays up to their exits number `K` and the integers. `chr_c`: the characters given the codes of the complete rays and
the integers, on the samples on which the rays escape.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMix

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_2Meas
  IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N30_5Fin IGBlueprint.Lib.N30_5FinFam IGBlueprint.Lib.N30_4FinJoi LQGMetric

variable {n : ℕ} {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω}

/-- Generating tests converge to a test, with the Green forms of an open set. -/
theorem seq_on {U A : Window} (hU : U = ⊤ ∨ ZBAdmissible U) (hAU : A ≤ U) (hA : ZBAdmissible A) (φ : Test U) :
    ∃ j : ℕ → ℕ × ℕ, (∀ g : Fld U, Tendsto (fun k => g (distGen U (j k))) atTop (𝓝 (g φ))) ∧
      Tendsto (fun k => greenCov (points A) (distGen U (j k)) (distGen U (j k))) atTop (𝓝 (greenCov (points A) φ φ)) := by
  rcases hU with rfl | hU
  · obtain ⟨j, h1, h2⟩ := gen_seq φ
    refine ⟨j, h1, ?_⟩
    rcases (points A).eq_empty_or_nonempty with h | h
    · rw [h]
      simp only [N29_8Plane.greenCov_empty]; exact tendsto_const_nhds
    · exact h2 A (anch_of_adm hA h) h
  · obtain ⟨j, hj⟩ := N27_1Fin.exists_seq_test φ
    exact ⟨j, fun g => (g.continuous.tendsto φ).comp hj, N27_1Fin.tendsto_cov hU hAU hj⟩

/-- **The characters in the fibres, on an event.** -/
theorem char_on [IsProbabilityMeasure P] {U : Window} (hU : U = ⊤ ∨ ZBAdmissible U) {F : Ω → X} {K : X → Measure (Fld U)}
    {h M : Ω → Fld U} (hK : Given P F h K) {A : Ω → Window} {E : Set Ω}
    (hA : ∀ᵐ x ∂P, x ∈ E → A x ≤ U ∧ ZBAdmissible (A x))
    (hG : ∀ φ : Test U, ∀ᵐ x ∂P, x ∈ E → condExp (readSigma P F) P (fun y => cis (h y φ)) x =
      charGaussian (M x φ) (greenCov (points (A x)) φ φ)) :
    ∀ᵐ x ∂P, x ∈ E → ∀ φ : Test U, ∫ T, cis (T φ) ∂K (F x) = charGaussian (M x φ) (greenCov (points (A x)) φ φ) := by
  have : Nonempty (Fld U) := ⟨0⟩
  have hc : Continuous cis := N22_1Fin.continuous_cis
  have hm : ∀ φ : Test U, Measurable fun T : Fld U => cis (T φ) := fun φ => hc.measurable.comp (measurable_distOn_apply φ)
  have h1 : ∀ᵐ x ∂P, ∀ j : ℕ × ℕ, x ∈ E → ∫ T, cis (T (distGen U j)) ∂K (F x) =
      charGaussian (M x (distGen U j)) (greenCov (points (A x)) (distGen U j) (distGen U j)) := by
    rw [ae_all_iff]; intro j
    filter_upwards [N27_3K1.fib_condExp hK (hm (distGen U j)) fun x => (N22_1Fin.norm_cis _).le, hG (distGen U j)]
      with x h2 h3 hx
    rw [← h2, h3 hx]
  have hp : ∀ᵐ x ∂P, IsProbabilityMeasure (K (F x)) := ae_of_ae_map hK.1 hK.2.2.2.1
  filter_upwards [h1, hA, hp] with x h2 h3 h4 hx φ
  obtain ⟨j, hj, hj'⟩ := seq_on hU (h3 hx).1 (h3 hx).2 φ
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have h7 := (hcc.tendsto _).comp ((hj (M x)).prodMk_nhds hj')
  refine tendsto_nhds_unique ?_ (h7.congr fun i => (h2 (j i) hx).symm)
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
    (integrable_const _) (fun k => ae_of_all _ fun h => (N22_1Fin.norm_cis _).le) (ae_of_all _ fun T => ?_)
  · exact (hm _).aestronglyMeasurable
  · exact (hc.tendsto _).comp (hj T)

/-- A disintegration given an equivalent observation. -/
theorem given_tr {C : Type} [MeasurableSpace C] {F : Ω → X} {G : Ω → Y} {J : Ω → C} {K : X → Measure C} (h : Given P F J K)
    (hG : AEMeasurable G P) {f : Y → X} (hf : Measurable f) (hfe : ∀ᵐ x ∂P, f (G x) = F x) {g : X → Y} (hg : Measurable g)
    (hge : ∀ᵐ x ∂P, g (F x) = G x) : Given P G J (K ∘ f) := by
  have e0 : (P.map G).map f = P.map F := by
    rw [AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hG]
    exact Measure.map_congr hfe
  refine ⟨hG, h.2.1, ?_, ?_, fun A B hA hB => ?_⟩
  · have h1 := h.2.2.1
    rw [← e0] at h1
    exact h1.comp_measurable hf
  · have h1 := h.2.2.2.1
    rw [← e0] at h1
    exact ae_of_ae_map hf.aemeasurable h1
  have e1 : P {x | G x ∈ A ∧ J x ∈ B} = P {x | F x ∈ g ⁻¹' A ∧ J x ∈ B} := by
    refine measure_congr ?_
    filter_upwards [hge] with x hx
    show (G x ∈ A ∧ J x ∈ B) = (g (F x) ∈ A ∧ J x ∈ B)
    rw [hx]
  rw [e1, h.2.2.2.2 _ _ (hg hA) hB]
  have e2 : (F ⁻¹' (g ⁻¹' A) : Set Ω) =ᵐ[P] G ⁻¹' A := by
    filter_upwards [hge] with x hx
    show (g (F x) ∈ A) = (G x ∈ A)
    rw [hx]
  rw [setLIntegral_congr e2]
  exact lintegral_congr_ae (ae_restrict_of_ae (hfe.mono fun x hx => by
    show K (F x) B = K (f (G x)) B
    rw [hx]))

/-! ### The two observations -/

variable {d : Survey n} {L : Finset (Fin n)} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray} {K : ℕ}

/-- The codes and the integers. -/
abbrev Ob (n : ℕ) (L : Finset (Fin n)) := Cod n × (Fin L.card → ℤ)

/-- The rays up to their exits number `K`, with the integers. -/
def oA (d : Survey n) (L : Finset (Fin n)) (h : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray) (K : ℕ) (x : Ω) : Ob n L :=
  (ac K (cc d L (γ x)), (rC (d := d) L h γ).J x)

/-- The complete rays, with the integers. -/
def oC (d : Survey n) (L : Finset (Fin n)) (h : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray) (x : Ω) : Ob n L :=
  (cc d L (γ x), (rC (d := d) L h γ).J x)

theorem bgU (hs : d.samples P h γ) : d.b.U = ⊤ ∨ ZBAdmissible d.b.U := by
  rcases bg_cases hs.2.2.2.1 with ⟨-, U, m, h3, h4, -⟩ | ⟨hU, -⟩
  · right; rw [h3]; exact h4.2
  · left; exact hU

variable [NeZero n]

/-- Observations which are read from the records, and conversely. -/
theorem ob_of {r : SurveyRun d L.card Ω} (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all)
    {c : Ω → Cod n} (h1 : ∀ᵐ x ∂P, unz L (r.Z x) = c x) {ζ : Cod n → Reports n} (hζ : Measurable ζ)
    (h2 : ∀ᵐ x ∂P, ζ (c x) = r.Z x) :
    AEMeasurable (fun x => (c x, r.J x)) P ∧
      (∃ g : Reports n → Ob n L, Measurable g ∧ ∀ᵐ x ∂P, g (r.R x) = (c x, r.J x)) ∧
      Measurable (fun q : Ob n L => toR (ζ q.1, q.2)) ∧ ∀ᵐ x ∂P, toR (ζ (c x), r.J x) = r.R x := by
  obtain ⟨-, -, ⟨hR, f, hf, hfe⟩, -⟩ := N30_2FinJ.recovers_marks (r := r) hs ha
  have hg : Measurable fun R : Reports n => (unz (n := n) L (f R).1, (f R).2) := ((measurable_unz (n := n) (L := L)).comp hf.fst).prodMk hf.snd
  have hge : ∀ᵐ x ∂P, (unz L (f (r.R x)).1, (f (r.R x)).2) = (c x, r.J x) := by
    filter_upwards [hfe, h1] with x a1 a2
    rw [a1, a2]
  refine ⟨(hg.comp_aemeasurable hR).congr hge, ⟨_, hg, hge⟩, (measurable_toR (n := n) (m := L.card)).comp ((hζ.comp measurable_fst).prodMk measurable_snd), ?_⟩
  filter_upwards [h2] with x a1
  rw [a1, N30_2FinJ.J_eq]
  exact toR_eq (n := n) (m := L.card) d.b.U d.z (r.γ x) (r.s x)

/-- **The characters given the rays up to their exits number `K`.** -/
theorem chr_a (hL : L.Nonempty) (hs : d.samples P h γ) : AEMeasurable (oA d L h γ K) P ∧
    AEMeasurable (rC (d := d) L h γ).field P ∧
    ∃ (M : Ob n L → Fld d.b.U) (W : Ob n L → Window), Chr P (oA d L h γ K) (rC (d := d) L h γ).field M W ∧
      (∀ᵐ x ∂P, W (oA d L h γ K x) = (rA (d := d) L h γ K).complement x) ∧
      ∀ᵐ x ∂P, W (oA d L h γ K x) ≤ d.b.U ∧ ZBAdmissible (W (oA d L h γ K x)) ∧
        HarmonicDist (M (oA d L h γ K x)) (points (W (oA d L h γ K x))) := by
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  have hrg := (N30_2FinG.ae_rays hs).2
  have hG : Geo P (rA (d := d) L h γ K) := geo_A hs
  have hF := hG.fit
  have hpos : ∀ᵐ x ∂P, x ∈ (rA (d := d) L h γ K).positive := ae_of_all _ fun x =>
    ⟨⟨0, Finset.card_pos.2 hL⟩, by show RayCut.cut _ ≠ .seed; simp⟩
  have e1 : ∀ᵐ x ∂P, (rA (d := d) L h γ K).J x = (rC (d := d) L h γ).J x := hrg.mono fun x hx => (same_J hx).2
  have e2 : ∀ᵐ x ∂P, (rA (d := d) L h γ K).field x = (rC (d := d) L h γ).field x := hrg.mono fun x hx => same_field hx
  obtain ⟨a1, ⟨g, a2, a3⟩, a4, a5⟩ := ob_of (r := rA (d := d) L h γ K) hs hF.2.1 (c := fun x => ac K (cc d L (γ x)))
    (hrg.mono fun x hx => unz_A hx) (measurable_zA (d := d) (K := K)) (hrg.mono fun x hx => zA_eq hx)
  have e3 : ∀ᵐ x ∂P, (ac K (cc d L (γ x)), (rA (d := d) L h γ K).J x) = oA d L h γ K x := e1.mono fun x hx => by
    show _ = (_, _); rw [hx]
  obtain ⟨M, W, b1, b2, b3⟩ := N30_4FinCur.obs hG hpos
  have hF2 : AEMeasurable (rA (d := d) L h γ K).field P := N30_3Fin.aemeasurable_field _ hs hF.2.1.1 hG.2.2
  let ψ : Ob n L → Reports n := fun q => toR (zA d L K q.1, q.2)
  have hψ : ∀ᵐ x ∂P, ψ (oA d L h γ K x) = (rA (d := d) L h γ K).R x := by
    filter_upwards [a5, e3] with x c1 c2
    rw [← c2]; exact c1
  have hg : ∀ᵐ x ∂P, g ((rA (d := d) L h γ K).R x) = oA d L h γ K x := by
    filter_upwards [a3, e3] with x c1 c2
    rw [← c2]; exact c1
  refine ⟨a1.congr e3, hF2.congr e2, fun q => M (ψ q), fun q => W (ψ q), fun Q hQ => ?_, ?_, ?_⟩
  · have hR : AEMeasurable (rA (d := d) L h γ K).R P := N25_1Fin.aemeasurable_record_all hF.2.1
    have hQ' : Given P (oA d L h γ K) (rA (d := d) L h γ K).field Q := by
      obtain ⟨q1, q2, q3, q4, q5⟩ := hQ
      refine ⟨q1, hF2, q3, q4, fun A B hA hB => ?_⟩
      rw [← q5 A B hA hB]
      refine measure_congr (e2.mono fun x hx => ?_)
      show (_ ∧ (rA (d := d) L h γ K).field x ∈ B) = (_ ∧ _)
      rw [hx]
    have h1 := b1 _ (given_tr hQ' hR a2 hg a4 hψ)
    filter_upwards [h1, hψ, hg] with x c1 c2 c3 φ
    have c4 := c1 φ
    rw [Function.comp_apply, c3] at c4
    rw [c4, c2]
  · filter_upwards [b2, hψ] with x c1 c2
    show W (ψ _) = _
    rw [c2, c1]
  · filter_upwards [b2, b3, hψ] with x c1 c2 c3
    show W (ψ _) ≤ _ ∧ ZBAdmissible (W (ψ _)) ∧ HarmonicDist (M (ψ _)) (points (W (ψ _)))
    rw [c3, c1]; exact c2

/-- **The characters given the complete rays**, on the samples on which they escape. -/
theorem chr_c [IsProbabilityMeasure P] (hM : ∀ m, MarkedOn d m) (hL : L.Nonempty) (hs : d.samples P h γ) : AEMeasurable (oC d L h γ) P ∧
    ∃ (M : Ob n L → Fld d.b.U) (W : Ob n L → Window),
      (∀ᵐ x ∂P, W (oC d L h γ x) = (rC (d := d) L h γ).complement x ∧ ZBAdmissible (W (oC d L h γ x))) ∧
      ∀ᵐ x ∂P, (∀ l ∈ L, Ray.escapes d.b.U (d.z l) (γ x l)) →
        HarmonicDist (M (oC d L h γ x)) (points (W (oC d L h γ x))) ∧
        ∀ Q : Ob n L → Measure (Fld d.b.U), Q = condDistrib (rC (d := d) L h γ).field (oC d L h γ) P → ∀ φ : Test d.b.U,
          ∫ T, cis (T φ) ∂Q (oC d L h γ x) =
            charGaussian (M (oC d L h γ x) φ) (greenCov (points (W (oC d L h γ x))) φ φ) := by
  have hrg := (N30_2FinG.ae_rays hs).2
  have ha := adapted_C (L := L) (h := h) hs
  have hpos : ∀ x, x ∈ (rC (d := d) L h γ).positive := fun x =>
    ⟨⟨0, Finset.card_pos.2 hL⟩, by show RayCut.full ≠ .seed; simp⟩
  have e : P.restrict (rC (d := d) L h γ).positive = P := Measure.restrict_eq_self_of_ae_mem (ae_of_all _ hpos)
  obtain ⟨M, hM'⟩ := hM _ P (rC (d := d) L h γ) hs ha
  rw [e] at hM'
  obtain ⟨⟨hR, f, hf, hfe⟩, h1, h2⟩ := hM'
  obtain ⟨a1, ⟨g, a2, a3⟩, a4, a5⟩ := ob_of (r := rC (d := d) L h γ) hs ha (c := fun x => cc d L (γ x))
    (hrg.mono fun x hx => unz_C hx) measurable_zC (hrg.mono fun x hx => zC_eq hx)
  let ψ : Ob n L → Reports n := fun q => toR (zC L q.1, q.2)
  have hψ : ∀ᵐ x ∂P, ψ (oC d L h γ x) = (rC (d := d) L h γ).R x := a5
  have hW : ∀ᵐ x ∂P, N30_2Cpl.readWin d.b.U d.z ((rC (d := d) L h γ).R x) = (rC (d := d) L h γ).complement x := by
    filter_upwards [hrg] with x h3
    exact (outside_eq_readWin' (s := (rC (d := d) L h γ).s x) .all (fun i => by show True; trivial) h3).symm
  have hadm : ∀ᵐ x ∂P, ZBAdmissible ((rC (d := d) L h γ).complement x) :=
    (N30_5FinMkCov.ae_adm hs).mono fun x hx => hx _ _ (hpos x)
  refine ⟨a1, fun q => f (ψ q), fun q => N30_2Cpl.readWin d.b.U d.z (ψ q), ?_, ?_⟩
  · filter_upwards [hψ, hW, hadm] with x c1 c2 c3
    rw [c1, c2]; exact ⟨rfl, c3⟩
  · have hH := (chr_a (K := 0) hL hs).2.1
    have hsig : readSigma P (rC (d := d) L h γ).R = readSigma P (oC d L h γ) :=
      N24_3Fin.readSigma_eq a2 a4 (a3.mono fun x hx => hx.symm) (a5.mono fun x hx => hx.symm)
    have hesc : ∀ x, (∀ l ∈ L, Ray.escapes d.b.U (d.z l) (γ x l)) → x ∈ esc (rC (d := d) L h γ) := fun x hx =>
      Or.inr fun j _ => hx _ (en_mem L j)
    have h3 := char_on (bgU hs) (N22_1Fin.given_condDistrib a1 hH) (M := M) (A := (rC (d := d) L h γ).complement)
      (E := {x | ∀ l ∈ L, Ray.escapes d.b.U (d.z l) (γ x l)}) (hadm.mono fun x hx _ => ⟨outside_le _ _ _ _, hx⟩)
      (fun φ => (h2 φ).mono fun x hx hxe => by
        have h4 := hx (hesc x hxe)
        rw [hsig] at h4; exact h4)
    filter_upwards [hψ, hW, hfe, h1, h3] with x c1 c2 c3 c4 c5 hx
    rw [c1, c2, c3]
    refine ⟨c4 (hesc x hx), fun Q hQ φ => ?_⟩
    rw [hQ]
    exact c5 hx φ

end IGBlueprint.Lib.N30_5FinMix
