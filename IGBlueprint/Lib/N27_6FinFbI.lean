import IGBlueprint.Lib.N27_6FinFbH
import IGBlueprint.Lib.N27_6FinFbD
import IGBlueprint.Lib.N27_6FinRte

/-!
# Node 27.6: the field given the whole ray

`fibres`: given the whole ray the field is a zero boundary field on the rest of the window plus a harmonic mean. The mean has the
values of the original mean at the wall, the values of the mean of the path at its sides, and it does not grow fast at the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib LQGMetric

variable {p : Seed} {U V : Window} {m g : ℂ → ℝ} {W : WallCollar} {γ : Ray} {μ : Measure (Fld U)} {M : Fld U}

theorem measurable_sub_reg (N : Fld U) : Measurable fun h : Fld U => h - N :=
  (N27_3K1.measurable_sub_fld2 measurable_fst measurable_snd).comp (measurable_id.prodMk (measurable_const (a := N)))

theorem measurable_GG (c : ℝ) : Measurable fun X : Fld U => GG U c X := by
  simp only [GG_eq]
  refine Measurable.tsum fun n => Measurable.tsum fun j => ?_
  have : IsFiniteMeasure (volume.restrict (SS U n j)) := ⟨by rw [Measure.restrict_apply_univ]; exact (SS_cpt U n j).measure_lt_top⟩
  have h1 : Measurable (Function.uncurry fun (X : Fld U) (y : ℂ) => ee U c n j X y) := measurable_ee n j measurable_id c
  have h2 : Measurable fun X : Fld U => ∫⁻ y in SS U n j, ee U c n j X y :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (SS U n j)) h1
  exact h2.const_mul _

/-- The law in the fibre. -/
theorem FibL.law (B : FibL U γ μ V g M) (hU : ZBAdmissible U) : μ.map (restrictField V) = gffLaw V g := by
  have := B.prob
  have hV := InteractingSLE.GFF.zbAdmissible_mono B.sub hU
  have hm := har_int V.isOpen B.har
  refine N27_1Fin.map_eq_gff hV hm (N26_1Fin.gff_of_char hV hm (N2_3R.measurable_restrictField B.sub) fun φ => ?_)
  have e : (asTest U φ : ℂ → ℝ) = φ := N2_3.coe_asTest φ (φ.tsupport_subset.trans B.sub)
  have h4 := B.chr (asTest U φ)
  rw [B.rep _ (by rw [e]; exact φ.tsupport_subset), e] at h4
  rw [← h4]
  refine integral_congr_ae (ae_of_all _ fun x' => ?_)
  show cis (restrictField V x' φ) = _
  rw [N2_3R.restrictField_apply B.sub]

theorem measurable_GGs (c : ℝ) (N : Fld U) : Measurable fun h : Fld U => GG U c (h - N) :=
  Measurable.comp (g := fun X : Fld U => GG U c X) (f := fun h : Fld U => h - N) (measurable_GG c) (measurable_sub_reg N)

/-- The exponential integral of the field is finite. -/
theorem gff_int (hp : p.good) (hU : properData U m) : ∃ c : ℝ, 0 < c ∧ ∫⁻ h, GG U c (h - regular U m) ∂gffLaw U m < ⊤ := by
  obtain ⟨c, hc, hG⟩ := GG_int hU.1
  refine ⟨c, hc, ?_⟩
  have hE := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hU
  have hJ := (hE.pres _ (hE.ex.1 0).1).1
  have hJp := hJ.1
  have hs : Measurable fun x : ExitPair U => x.2 - regular U m :=
    N27_3K1.measurable_sub_fld2 measurable_snd measurable_const
  have hch : ∀ φ : Test U, ∫ x, cis (x.2 φ) ∂exitJoint p m (exhauster U 0) U =
      charGaussian (regular U m φ) (greenCov (points U) φ φ) := fun φ => by
    rw [N26_1Fin.gff_char hU.1.2 hJ φ, reg_rep hU φ φ.tsupport_subset]
  have h1 : ∫⁻ x, GG U c (x.2 - regular U m) ∂exitJoint p m (exhauster U 0) U < ⊤ := hG hs fun φ => by
    have := char_sub (N := regular U m) hch φ
    rwa [sub_self] at this
  rw [← N22_1Fin.gff_map_eq hU hJ, lintegral_map (measurable_GGs c _) measurable_snd]
  exact h1

/-- A finite mean is finite in the fibres. -/
theorem fib_fin {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y] {P : Measure (X × Y)} [IsFiniteMeasure P]
    {K : X → Measure Y} (hK : Given P Prod.fst Prod.snd K) {G : Y → ℝ≥0∞} (hG : Measurable G) (h : ∫⁻ x, G x.2 ∂P < ⊤) :
    ∀ᵐ γ ∂P.map Prod.fst, ∫⁻ h, G h ∂K γ < ⊤ := by
  obtain ⟨κ, hκ, hκK, hj⟩ := N1_1.map_pair_eq_compProd hK
  have e : P.map (fun x => (x.1, x.2)) = P := Measure.map_id
  rw [e] at hj
  have h4 := Measure.lintegral_compProd (μ := P.map Prod.fst) (κ := κ) (f := fun x => G x.2) (hG.comp measurable_snd)
  rw [← hj] at h4
  filter_upwards [ae_lt_top (hG.lintegral_kernel (κ := κ)) (h4 ▸ h).ne, hκK] with γ a b
  rwa [← b]

/-- The exponential integral is finite in the fibres. -/
theorem fib_int (hp : p.good) (hq : p.q < 4) (hU : properData U m) {K : Ray → Measure (Fld U)}
    (hK : Given (maximal p U m) Prod.fst Prod.snd K) : ∃ c : ℝ, 0 < c ∧
      ∀ᵐ γ ∂(maximal p U m).map Prod.fst, ∫⁻ h, GG U c (h - regular U m) ∂K γ < ⊤ := by
  have hprob : IsProbabilityMeasure (maximal p U m) := (rec_lawG hp hq hU 0 0).1
  obtain ⟨c, hc, h2⟩ := gff_int hp hU
  refine ⟨c, hc, fib_fin hK (measurable_GGs c (regular U m)) ?_⟩
  rw [← max_snd hp hU, lintegral_map (measurable_GGs c _) measurable_snd] at h2
  exact h2

theorem ae_imp {X : Type} [MeasurableSpace X] {ν : Measure X} {a : Prop} {Q : X → Prop} (h : a → ∀ᵐ x ∂ν, Q x) :
    ∀ᵐ x ∂ν, a → Q x := by
  by_cases ha : a
  · exact (h ha).mono fun x hx _ => hx
  · exact ae_of_all _ fun x h => absurd h ha

/-- **The field given the whole ray.** -/
theorem fibres : Fibres := by
  intro p U m W hp hq hU hW K hK
  obtain ⟨c, hc, hG⟩ := fib_int hp hq hU hK
  have h1 := to_fibres hp hq hU hK (Q := fun _ h => ∀ a r : ℚ, bankChart (points U) r (fun w => W.f (((a : ℝ) : ℂ) + w)) →
    N37_2Fin.Nice r (pullAdd (hCap r) (fun w => W.f (((a : ℝ) : ℂ) + w)) (fun _ => 0) (h - regular U m)))
    (ae_all_iff.2 fun a => ae_all_iff.2 fun r => ae_imp fun hf => wall_nice hp hU hf)
  have h2 := to_fibres hp hq hU hK (Q := fun γ h => ∀ (s : ℚ) (n : ℕ), (s : ℝ) < Ray.endTime U γ n → ∃ N : Fld U,
    (γ n).grounded p m s N ∧ ∀ a r : ℚ, (r : ℝ) ≤ 1 → bankChart (points U \ (γ n).trace s) r (cc ((γ n).trace s) a) →
        N37_2Fin.Nice r (pullAdd (hCap r) (cc ((γ n).trace s) a) (fun _ => 0) (h - N))) (stage_nice hp hq hU)
  filter_upwards [fibL hp hq hU hK, (max_std hp hq hU).2.2, hG, h1, h2] with γ b1 b2 b3 b4 b5
  obtain ⟨V, g, M, B⟩ := b1
  have hμ := B.prob
  have b6 : ∀ᵐ h ∂K γ, ∀ a r : ℚ, bankChart (points V) r (fun w => W.f (((a : ℝ) : ℂ) + w)) →
      N37_2Fin.Nice r (pullAdd (hCap r) (fun w => W.f (((a : ℝ) : ℂ) + w)) (fun _ => 0) (h - M)) :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun r => ae_imp fun hf => B.nice hU.1.2 hf
  have b7 : ∀ᵐ h ∂K γ, ∀ (s : ℚ) (n : ℕ) (a r : ℚ), bankChart (points V) r (cc ((γ n).trace s) a) →
      N37_2Fin.Nice r (pullAdd (hCap r) (cc ((γ n).trace s) a) (fun _ => 0) (h - M)) :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun n => ae_all_iff.2 fun a => ae_all_iff.2 fun r => ae_imp fun hf => B.nice hU.1.2 hf
  obtain ⟨h, c4, c5, c6, c7⟩ := (b4.and (b5.and (b6.and b7))).exists
  have R : Res p U m W γ V M h := ⟨c6, c4, c7, c5⟩
  exact ⟨V, g, B.sub, B.pts, B.har, B.law hU.1.2, fun y ρ h1 h2 h3 => B.wall hU hW R h1 h2 h3,
    fun q e he ha hc θ ρ h1 h2 => B.path hU b2.fine R he ha hc h1 h2, B.grow hU hc b3⟩

end IGBlueprint.Lib.N27_6Fin
