import IGBlueprint.Lib.PrintedP5LineDefs
import IGBlueprint.Lib.N25_3
import IGBlueprint.Lib.N30_2FinBank
import IGBlueprint.Lib.PrintedP5P8dBorel
import IGBlueprint.Lib.PrintedP5P8dGreen
import IGBlueprint.Lib.PrintedP5P8dOffLine
import IGBlueprint.Lib.PrintedP5P8dWalls

/-!
# IG IV, Theorem 1.7: three lemmas about two lines

The union of two local sets, the passage of the values on a line to a larger set, and the continuity of the Green
covariance when a wall grows or a domain grows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

/-! ## The union of two local sets

The union itself is the second clause of 25.3. -/

/-- Two sets read from the field and from two further samples, the second of which is independent of the field and of
the first, are independent given the field. -/
theorem independentOver_two {Ω G Z : Type} [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace Z]
    {b : Background} (P : Measure Ω) [IsProbabilityMeasure P]
    {h : Ω → Fld b.U} {γ : Ω → G} {ζ : Ω → Z}
    (hh : AEMeasurable h P) (hγ : AEMeasurable γ P) (hζ : AEMeasurable ζ P)
    (hi : IndepFun (fun x => (h x, γ x)) ζ P)
    (F : Fld b.U × G → Window) (F' : Fld b.U × Z → Window) (hF : Measurable F) (hF' : Measurable F')
    (A : Ω → Fin 2 → Window)
    (h0 : ∀ᵐ x ∂P, A x 0 = F (h x, γ x)) (h1 : ∀ᵐ x ∂P, A x 1 = F' (h x, ζ x)) :
    IndependentOver P h A := by
  set h' := hh.mk h with hh'
  set γ' := hγ.mk γ with hγ'
  set ζ' := hζ.mk ζ with hζ'
  have hhm : Measurable h' := hh.measurable_mk
  have hγm : Measurable γ' := hγ.measurable_mk
  have hζm : Measurable ζ' := hζ.measurable_mk
  have hi' : IndepFun (fun x => (h' x, γ' x)) ζ' P := by
    refine hi.congr ?_ hζ.ae_eq_mk
    filter_upwards [hh.ae_eq_mk, hγ.ae_eq_mk] with x e1 e2
    rw [e1, e2]
  set a : Ω → Window := fun x => F (h' x, γ' x) with ha
  have ham : Measurable a := hF.comp (hhm.prodMk hγm)
  set κ : Kernel (Fld b.U) Window := condDistrib a h' P with hκ
  have : IsProbabilityMeasure (P.map ζ') := (Measure.isProbabilityMeasure_map_iff hζm.aemeasurable).2 ‹_›
  set ρ : Kernel (Fld b.U) Window :=
    (Kernel.id ×ₖ Kernel.const (Fld b.U) (P.map ζ')).map F' with hρ
  have : IsMarkovKernel ρ := Kernel.IsMarkovKernel.map _ hF'
  have hρx : ∀ x (s : Set Window), MeasurableSet s → ρ x s = P.map ζ' {z | F' (x, z) ∈ s} := by
    intro x s hs
    rw [hρ, Kernel.map_apply' _ hF' _ hs, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_apply measurable_prodMk_left (hF' hs)]
    rfl
  set e := MeasurableEquiv.finTwoArrow (α := Window) with he
  set K : Fld b.U → Measure (Fin 2 → Window) := fun x => (κ x).prod (ρ x) |>.map e.symm with hK
  have hKk : K = fun x => (κ ×ₖ ρ).map e.symm x := by
    funext x
    rw [Kernel.map_apply _ e.symm.measurable, Kernel.prod_apply]
  have hKm : Measurable K := by
    rw [hKk]
    exact Kernel.measurable _
  have hKp : ∀ x, IsProbabilityMeasure (K x) := fun x =>
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).2 inferInstance
  have hAe : A =ᵐ[P] fun x => e.symm (a x, F' (h' x, ζ' x)) := by
    filter_upwards [h0, h1, hh.ae_eq_mk, hγ.ae_eq_mk, hζ.ae_eq_mk] with x e0 e1 eh eγ eζ
    funext i
    rw [← hh'] at eh
    rw [← hγ'] at eγ
    rw [← hζ'] at eζ
    fin_cases i
    · show A x 0 = a x
      rw [e0, ha, eh, eγ]
    · show A x 1 = F' (h' x, ζ' x)
      rw [e1, eh, eζ]
  have hAm : AEMeasurable A P :=
    (e.symm.measurable.comp (ham.prodMk (hF'.comp (hhm.prodMk hζm)))).aemeasurable.congr hAe.symm
  have emap : P.map h = P.map h' := Measure.map_congr hh.ae_eq_mk
  refine ⟨K, ⟨hh, hAm, hKm.aemeasurable, ae_of_all _ hKp, fun S B hS hB => ?_⟩, ae_of_all _ fun x => ?_⟩
  swap
  · have m : MeasurePreserving e.symm ((κ x).prod (ρ x)) (Measure.pi ![κ x, ρ x]) :=
      (measurePreserving_finTwoArrow_vec (κ x) (ρ x)).symm _
    have : ∀ i, IsProbabilityMeasure (![κ x, ρ x] i) := fun i => by
      fin_cases i
      · exact (inferInstance : IsProbabilityMeasure (κ x))
      · exact (inferInstance : IsProbabilityMeasure (ρ x))
    show iIndepFun (fun i (z : Fin 2 → Window) => z i) (K x)
    have eK : K x = Measure.pi ![κ x, ρ x] := m.map_eq
    rw [eK]
    exact iIndepFun_pi (μ := ![κ x, ρ x]) (X := fun _ z => z) fun _ => aemeasurable_id
  set B' : Set (Window × Window) := e.symm ⁻¹' B with hB'
  have hB'm : MeasurableSet B' := e.symm.measurable hB
  -- the left side, on the space of `(h, a)` and `ζ`
  set T : Set ((Fld b.U × Window) × Z) :=
    {q | q.1.1 ∈ S ∧ (q.1.2, F' (q.1.1, q.2)) ∈ B'} with hT
  have hTm : MeasurableSet T :=
    (measurable_fst.comp measurable_fst hS).inter
      (((measurable_snd.comp measurable_fst).prodMk
        (hF'.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))) hB'm)
  have hpair : Measurable fun x => (h' x, a x) := hhm.prodMk ham
  have hind : IndepFun (fun x => (h' x, a x)) ζ' P :=
    hi'.comp (φ := fun p : Fld b.U × G => (p.1, F p)) (ψ := id) (measurable_fst.prodMk hF) measurable_id
  have hlaw : P.map (fun x => ((h' x, a x), ζ' x)) = (P.map fun x => (h' x, a x)).prod (P.map ζ') :=
    (indepFun_iff_map_prod_eq_prod_map_map hpair.aemeasurable hζm.aemeasurable).1 hind
  have hL : P {ω | h ω ∈ S ∧ A ω ∈ B} = P.map (fun x => ((h' x, a x), ζ' x)) T := by
    rw [Measure.map_apply (hpair.prodMk hζm) hTm]
    refine measure_congr ?_
    filter_upwards [hh.ae_eq_mk, hAe] with x e1 e2
    rw [← hh'] at e1
    change (h x ∈ S ∧ A x ∈ B) = (h' x ∈ S ∧ (a x, F' (h' x, ζ' x)) ∈ B')
    rw [e1, e2]
    rfl
  set f : Fld b.U × Window → ℝ≥0∞ := fun p => S.indicator (fun _ => (1 : ℝ≥0∞)) p.1 *
    ρ p.1 (Prod.mk p.2 ⁻¹' B') with hf
  have hρm : Measurable fun p : Fld b.U × Window => ρ p.1 (Prod.mk p.2 ⁻¹' B') := by
    have := Kernel.measurable_kernel_prodMk_left (κ := ρ.comap Prod.fst measurable_fst)
      (t := {q : (Fld b.U × Window) × Window | (q.1.2, q.2) ∈ B'})
      (((measurable_snd.comp measurable_fst).prodMk measurable_snd) hB'm)
    exact this
  have hfm : Measurable f :=
    ((measurable_const.indicator hS).comp measurable_fst).mul hρm
  have hsec : ∀ p : Fld b.U × Window, P.map ζ' (Prod.mk p ⁻¹' T) = f p := by
    intro p
    by_cases hp : p.1 ∈ S
    · have : Prod.mk p ⁻¹' T = {z | F' (p.1, z) ∈ Prod.mk p.2 ⁻¹' B'} := by
        ext z
        simp [hT, hp]
      rw [this, ← hρx p.1 _ (measurable_prodMk_left hB'm), hf]
      simp [hp]
    · have : Prod.mk p ⁻¹' T = ∅ := by
        ext z
        simp [hT, hp]
      rw [this, hf]
      simp [hp]
  have hdis : P.map (fun x => (h' x, a x)) = P.map h' ⊗ₘ κ :=
    (compProd_map_condDistrib hhm.aemeasurable ham.aemeasurable).symm
  rw [hL, hlaw, Measure.prod_apply hTm]
  simp_rw [hsec]
  rw [hdis, Measure.lintegral_compProd hfm]
  have hin : ∀ x, ∫⁻ u, f (x, u) ∂κ x = S.indicator (fun x => K x B) x := by
    intro x
    have hKB : K x B = ∫⁻ u, ρ x (Prod.mk u ⁻¹' B') ∂κ x := by
      rw [hK]
      show ((κ x).prod (ρ x)).map e.symm B = _
      rw [Measure.map_apply e.symm.measurable hB, Measure.prod_apply (e.symm.measurable hB)]
    by_cases hx : x ∈ S
    · simp [hf, hx, hKB]
    · simp [hf, hx]
  simp_rw [hin]
  rw [lintegral_indicator hS]
  refine (setLIntegral_map (μ := P) (g := h') (f := fun x => K x B) hS
    ((Measure.measurable_coe hB).comp hKm) hhm).trans ?_
  have eS : (h ⁻¹' S : Set Ω) =ᵐ[P] h' ⁻¹' S := by
    filter_upwards [hh.ae_eq_mk] with x e1
    rw [← hh'] at e1
    change (h x ∈ S) = (h' x ∈ S)
    rw [e1]
  rw [setLIntegral_congr eS]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hh.ae_eq_mk] with x e1
  rw [← hh'] at e1
  rw [e1]

/-- The converse half of 25.3 with its mean, on the original probability space. In the plane the field is taken modulo
whole turns. -/
theorem exists_localMean {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {b : Background} (hb : b.valid) (ht : b.U = ⊤ → ∃ r > 0, b.gauge = .turns r)
    {h : Ω → Fld b.U} (hh : HasLawOn P h b.law)
    {A : Ω → Window} (hA : AEMeasurable A P) (hal : ∀ᵐ x ∂P, b.allowed (A x))
    (hc : Containment b P h A) :
    ∃ (D : Ω → Window) (M : Ω → Fld b.U), Measurable D ∧ A =ᵐ[P] D ∧ LocalMean b P h D M := by
  obtain ⟨D, hD, hDle, hAD, hcD⟩ := Lib.N25_3.WindowVersion hb hh hA hal hc
  rcases eq_or_ne b.U ⊤ with htop | htop
  · obtain ⟨r, hr, hg⟩ := ht htop
    have hm : b.m = 0 := by
      rcases hb with h1 | h1
      · exact absurd htop h1.2.1
      · exact h1.2.1
    have had : ∀ᵐ x ∂P, LQGMetric.ZBAdmissible (D x) := by
      filter_upwards [hal, hAD] with x h1 h2
      exact h2 ▸ h1.2 htop
    obtain ⟨U, m, g⟩ := b
    subst htop hg hm
    obtain ⟨M, hM⟩ := Lib.N25_3.TurnsMean hr hh hD had hcD
    exact ⟨D, M, hD, hAD, hM⟩
  · have h1 : Greenian b.U ∧ Harmonic (points b.U) b.m ∧ b.gauge = .absolute := by
      rcases hb with h1 | h1
      · exact ⟨h1.1, h1.2.2.1, h1.2.2.2⟩
      · exact absurd h1.1 htop
    have had : ∀ᵐ x ∂P, LQGMetric.ZBAdmissible (if D x = b.U then (⊥ : Window) else D x) := by
      refine Eventually.of_forall fun x => InteractingSLE.GFF.zbAdmissible_mono ?_ h1.1.2
      split_ifs
      exacts [bot_le, hDle x]
    obtain ⟨M, hM⟩ := Lib.N25_3.MaskedGerm hb hh hD hDle hcD (fun h => absurd h htop) had
    exact ⟨D, _, hD, hAD, Lib.N25_3.RestoreProper hb hh hD hDle hcD h1.1 htop h1.2.1 h1.2.2 hM⟩

/-! ## The values on a line pass to a larger set -/

/-- If the mean of the first set, a closed connected line, has the flow line values on an arc of it, then the mean of a
larger set has these values with the larger set in place of the line. -/
theorem offLine_larger (p : Seed) {Ω : Type} (G₁ G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hg : G₁ ≤ G) (ha : G ≤ mΩ)
    {b : Background} {h M₁ M : Ω → Fld b.U} {A B : Ω → Window} (hh : AEMeasurable h P)
    (hs : ∀ᵐ x ∂P, B x ≤ A x ∧ A x ≤ b.U)
    (hm₁ : letI := mΩ; SplitMean b P G₁ h A M₁) (hm : letI := mΩ; SplitMean b P G h B M)
    {K : Ω → Set ℂ} (hKcl : ∀ x, IsClosed (K x)) (hKc : ∀ x, IsPreconnected (K x))
    (hKm : ∀ (z : ℂ) (t : ℝ), MeasurableSet[G₁] {x | Disjoint (Metric.closedBall z t) (K x)})
    (hKA : ∀ᵐ x ∂P, b.wall (A x) = K x) :
    ∀ᵐ x ∂P, ∀ (a : OffRay) (J : Set ℝ) (v c : ℝ) (K₂ : Set ℂ),
      (∀ t ∈ J, a.pos t ∈ K x) → K x ⊆ K₂ → points (B x) = points b.U \ K₂ →
      offLine p a J v c (K x) (M₁ x) → offLine p a J v c K₂ (M x) := by
  filter_upwards [bank_oddAcross_half hg ha hh hs hm₁ hm hKcl hKc hKm hKA] with x hx
  intro a J v c K₂ hpos hKK hBx hoff s r hsr hIcc hinj
  obtain ⟨E, T, n, h1, h2, h3, h4⟩ := hoff s r hsr hIcc hinj
  refine ⟨E, T, n, h1, h2, h3, ?_⟩
  intro f G' R hR hfc hfi hfd hfm hGc hexp hreal ρ hρ
  have hfB : MapsTo f (halfDisk R) (points (B x)) := by rw [hBx]; exact hfm
  have hfmK : MapsTo f (halfDisk R) (points b.U \ K x) := fun z hz =>
    ⟨(hfm hz).1, fun h => (hfm hz).2 (hKK h)⟩
  have hbank : ∀ y ∈ Ioo (-R) R, f y ∈ K x := by
    intro y hy
    obtain ⟨t, ht, hGy⟩ := hreal y hy
    rw [← hexp y (real_mem_closure_halfDisk hy), hGy]
    exact hpos t (hIcc (Ioo_subset_Icc_self ht))
  obtain ⟨u1, a1, a2, a3⟩ := h4 f G' R hR hfc hfi hfd hfmK hGc hexp hreal ρ hρ
  obtain ⟨u2, b1, b2, b3⟩ := hx f R hR hfc hfi hfd hfB hbank ρ hρ
  refine ⟨u1 + u2, fun z hz => (a1 z hz).add (b1 z hz), fun z hz => ?_, fun z hz => ?_⟩
  · simp only [Pi.add_apply, a2 hz, b2 hz]; ring
  · simp only [Pi.add_apply, a3 z hz, b3 z hz]; ring

/-! ## The Green covariance -/

/-- Finitely many increasing connected walls: the covariance off the first `n` pieces tends to the covariance off the
closure of all of them. Nothing is assumed about the limit points. -/
theorem greenCov_walls_tendsto {ι : Type} [Finite ι] [Nonempty ι] (D : Window) (hD : Greenian D ∨ D = ⊤)
    (K : ι → ℕ → Set ℂ) (hcl : ∀ i n, IsClosed (K i n)) (hco : ∀ i n, IsConnected (K i n))
    (hnt : ∀ i, (K i 0).Nontrivial) (hm : ∀ i, Monotone (K i))
    (φ : Test D) :
    Tendsto (fun n => greenCov (points D \ ⋃ i, K i n) φ φ) atTop
      (𝓝 (greenCov (points D \ closure (⋃ i, ⋃ n, K i n)) φ φ)) := by
  exact greenCov_off_walls D hD hcl hco hnt hm φ

/-- Increasing domains. In the plane all of them miss one closed connected set with two points. -/
theorem greenCov_domains_tendsto (D : Window) (hD : Greenian D ∨ D = ⊤) (V : ℕ → Set ℂ)
    (ho : ∀ n, IsOpen (V n)) (hm : Monotone V) (hs : ∀ n, V n ⊆ points D)
    (hC : D = ⊤ → ∃ C : Set ℂ, IsClosed C ∧ IsConnected C ∧ C.Nontrivial ∧ Disjoint (⋃ n, V n) C)
    (φ : Test D) :
    Tendsto (fun n => greenCov (V n) φ φ) atTop (𝓝 (greenCov (⋃ n, V n) φ φ)) := by
  have h := dualNormSq_test_lt_top (W := ⟨⋃ n, V n, isOpen_iUnion ho⟩) hD (iUnion_subset hs) hC φ
  exact greenCov_tendsto_of_increasing V ho hm φ h.1 h.2

end IGBlueprint.PrintedIV
