import IGBlueprint.Lib.N30_2FinB1Move

/-!
# Node 30.2, step B1: the field given one stopped ray, for every good seed

`one_ray`: a ray of a proper window with a good seed, cut at the time of one request. Given its record the
field has a Green conditional law off the past; the mean is a measurable function `G` of the stopped trace
and the index, and one more turn adds `r u`, `u` the plate increment of the past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_2FinB1

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N30_2Fin
open IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_3K1 LQGMetric

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {U W : Window} {m : ℂ → ℝ} {z : ℂ}
  {θ : ℝ} {h : Ω → Fld U} {γ : Ω → Ray} {k : ℕ} {o : Option ℝ}

/-- The exit laws around the seed. -/
theorem laws (hp : p.good) (hD : Dom U m) (hz : z ∈ points U) (c : ℝ) :
    N25_1Fin.ExitLaws p (around U z) fun w => m (w + z) + c :=
  N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp
    (N30_2Around.properData_around c hD.1 hD.2.2.1 hD.2.1 hD.2.2.2 hz)

/-- The law of the ray in one stage, with the moved field. -/
theorem stage_law (hp : p.good) (hD : Dom U m) (hs : RaySample (.proper U m) p P z θ h γ) (k : ℕ) :
    HasLawOn P (fun x => (γ x k, moveField (around U z) z (θ * p.σ) (h x)))
      (exitJoint p (fun w => m (w + z) + θ * p.σ) (exhauster (around U z) k) (around U z)) := by
  have h2 := (laws hp hD hs.1 (θ * p.σ)).max.2.2 k
  have hlaw := sample_law hD.2.2.1 hs
  have h3 := hlaw.2
  have h4 : AEMeasurable (fun x => (γ x, moveField (around U z) z (θ * p.σ) (h x))) P := hlaw.1
  rw [← h3] at h2
  refine ⟨h2.1.comp_aemeasurable h4, ?_⟩
  rw [← h2.2, AEMeasurable.map_map_of_aemeasurable h2.1 h4]
  rfl

/-- **The time of one request on the sampled ray.** -/
theorem ray_stop (hp : p.good) (hD : Dom U m) (hs : RaySample (.proper U m) p P z θ h γ)
    (hW : (0 : ℂ) ∈ points W) (hWk : points W ⊆ points (exhauster (around U z) k)) (o : Option ℝ) :
    exitStop (exhauster (around U z) k)
      (P.map fun x => (γ x k, moveField (around U z) z (θ * p.σ) (h x))) (stp o W) := by
  have hE := laws hp hD hs.1 (θ * p.σ)
  rw [(stage_law hp hD hs k).2]
  exact stp_stop (hE.pres _ (hE.ex.1 k).1) hW hWk o

theorem ray_past (hp : p.good) (hD : Dom U m) (hs : RaySample (.proper U m) p P z θ h γ)
    (hW : (0 : ℂ) ∈ points W) (hWk : points W ⊆ points (exhauster (around U z) k)) (o : Option ℝ) :
    AEMeasurable (fun x => rcdAt (stp o W) (γ x k)) P ∧
      ∀ᵐ x ∂P, Past U z k (stp o W) (γ x k) ∧ Tendsto (γ x k).η atBot (𝓝 0) := by
  have hE := laws hp hD hs.1 (θ * p.σ)
  have h1 := stage_law hp hD hs k
  have hV := (hE.ex.1 k).1
  have pres := hE.pres _ hV
  have hT := stp_stop pres hW hWk o
  constructor
  · have hrec := N22_1Fin.aemeasurable_record (N22_1Fin.ae_good pres) hT.1.1
    rw [← h1.2] at hrec
    exact hrec.comp_aemeasurable h1.1
  · have h2 := (N22_1Fin.ae_adm pres).and hT.2
    rw [← h1.2] at h2
    filter_upwards [ae_of_ae_map h1.1 h2] with x a
    exact ⟨⟨a.1.good, a.1.geometricTo_le a.2, a.1.trace_subset hV.1 a.2, hV.2.2⟩, a.1.tendsto⟩

/-- **The field given one stopped ray.** -/
theorem one_ray [IsProbabilityMeasure P] (hp : p.good) (hD : Dom U m)
    (hs : RaySample (.proper U m) p P z θ h γ) (hW : (0 : ℂ) ∈ points W)
    (hWk : points W ⊆ points (exhauster (around U z) k)) (o : Option ℝ) :
    ∃ G : Curve × ℤ → Fld U, Measurable G ∧
      GreenGiven P (readSigma P fun x => rcdAt (stp o W) (γ x k)) h
        (fun x => G (pre (rcdAt (stp o W) (γ x k)), lab o W (exhauster (around U z) 0) (γ x k)))
        (fun x => points U \ hul z (rcdAt (stp o W) (γ x k))) ∧
      (∀ᵐ x ∂P, HarmonicDist
        (G (pre (rcdAt (stp o W) (γ x k)), lab o W (exhauster (around U z) 0) (γ x k)))
        (points U \ hul z (rcdAt (stp o W) (γ x k)))) ∧
      ∀ᵐ x ∂P, ∀ (n : ℤ) (g : ℂ → ℝ), plateau (hul z (rcdAt (stp o W) (γ x k))) U g 1 →
        G (pre (rcdAt (stp o W) (γ x k)), lab o W (exhauster (around U z) 0) (γ x k) + n) =
          G (pre (rcdAt (stp o W) (γ x k)), lab o W (exhauster (around U z) 0) (γ x k)) +
            (n * p.r) • plateU U (hul z (rcdAt (stp o W) (γ x k))) g := by
  have hE := laws hp hD hs.1 (θ * p.σ)
  have h1 := stage_law hp hD hs k
  obtain ⟨-, hpast⟩ := ray_past hp hD hs hW hWk o
  have hUz : ZBAdmissible U := hD.1.2
  have hUne : (U : Set ℂ).Nonempty := hD.2.1.nonempty
  set V := around U z with hVd
  set V₀ := exhauster V k with hV₀
  set T := stp o W with hTd
  set c := θ * p.σ with hc
  set lb := lab o W (exhauster V 0) with hlb
  set m' : ℂ → ℝ := fun w => m (w + z) + c with hm'
  set J := exitJoint p m' V₀ V
  set Φ : Ω → ExitPair V := fun x => (γ x k, moveField V z c (h x)) with hΦ
  have hV : exitWindow V₀ V := (hE.ex.1 k).1
  have hJ : ExitPrescription p m' V₀ J := hE.pres _ hV
  have hQ : UniqueExit p V m' V₀ := fun J J' h h' =>
    ((N22_1Fin.n22_1_of p V m' hp hE.data).1 V₀ hV).1.unique h h'
  have hprob : IsProbabilityMeasure J := hJ.1.1
  have hP := passive hp hE.data hV
  have hL : Label V₀ J T lb := stp_label hJ hW hWk (hE.ex.1 0).1.1
    (N22_1Fin.exhausts_mono hE.ex (Nat.zero_le k)) o
  obtain ⟨gM, hgM, hG, hturn⟩ := base hE.data hV hp.1 hJ hQ hP hL
  have htr := ae_trace hJ hL
  -- the mean of the prescription
  obtain ⟨N, hN, hNG⟩ := hJ.2.2 T hL.stop
  rw [readSigma_label hJ hP hL] at hG
  have hG' := greenGiven_congr hG (ae_of_all _ fun _ => rfl) (htr.mono fun x hx => by rw [hx])
  have hNg : N =ᵐ[J] fun x => gM (x.1.prefixTo (T x.1), lb x.1) :=
    mean_unique hE.data.1.2 (holes_trace (ae_adm hJ) T) (fun φ => gff_integrable hJ.1 φ) hNG hG'
  have hrec : AEMeasurable (fun x : ExitPair V => rcdAt T x.1) J :=
    N22_1Fin.aemeasurable_record (N22_1Fin.ae_good hJ) hL.stop.1.1
  have push : ∀ {q : ExitPair V → Prop}, (∀ᵐ x ∂J, q x) → ∀ᵐ x ∂P, q (Φ x) := fun {q} hq => by
    rw [← h1.2] at hq
    exact ae_of_ae_map h1.1 hq
  have hhul : ∀ x, hul z (rcdAt T (γ x k)) = (· + z) '' (γ x k).trace (T (γ x k)) :=
    fun x => hul_rcd z T (γ x k)
  have hpre : ∀ᵐ x ∂P, pre (rcdAt T (γ x k)) = (γ x k).prefixTo (T (γ x k)) :=
    hpast.mono fun x a => pre_rcd a.1.good a.2 a.1.geo
  have hmB : Measurable (moveField U (-z) (-c) : Fld V → Fld U) := measurable_back
  refine ⟨fun q => moveField U (-z) (-c) (gM q), hmB.comp hgM, ?_, ?_, ?_⟩
  · have pull := green_pull (F := fun x : ExitPair V => rcdAt T x.1) h1.1 h1.2 hrec measurable_snd hG'
    have back := green_back (z := z) (c := c) (h := h) (K := fun x => (γ x k).trace (T (γ x k)))
      (hpast.mono fun x a => a.1.closed) pull
    refine greenGiven_congr back (hpre.mono fun x hx => ?_) (ae_of_all _ fun x => by rw [hhul])
    show moveField U (-z) (-c) (gM ((γ x k).prefixTo (T (γ x k)), lb (γ x k))) = _
    rw [← hx]
  · filter_upwards [hpast, push hN, push hNg, hpre] with x a b d e
    obtain ⟨g, g1, g2, -⟩ := own_mean hE.data.1.2 hE.data.2.2.2.2 a.1.geo le_rfl a.1.sub_V b
    have h3 : HarmonicDist (N (Φ x)) (points V \ (γ x k).trace (T (γ x k))) := ⟨g, g1, g2⟩
    have h4 : N (Φ x) = gM (pre (rcdAt T (γ x k)), lb (γ x k)) := by rw [e]; exact d
    rw [hhul, ← h4]
    exact harmonic_back h3
  · obtain ⟨g₀, hg₀⟩ := N26_1Fin.exists_plateau hV.2.2.1 hV.2.2.2
    filter_upwards [hpast, push (ae_all_iff.2 (hturn g₀ hg₀)), push htr, push (ae_adm hJ), push hL.stop.2, hpre]
      with x a b d e f i n g hg
    have hK := a.1.closed
    have h3 := plateau_trace e hV.1 hg₀ f
    have h4 : gM (pre (rcdAt T (γ x k)), lb (γ x k) + n) = gM (pre (rcdAt T (γ x k)), lb (γ x k)) +
        (n * p.r) • plateU V ((γ x k).trace (T (γ x k))) g₀ := by
      rw [i, ← d]; exact b n
    show moveField U (-z) (-c) (gM _) = moveField U (-z) (-c) (gM _) + _
    rw [h4, back_plateU hUz hUne hK h3]
    rw [hhul] at hg ⊢
    have hK' : IsClosed ((· + z) '' (γ x k).trace (T (γ x k))) := (Homeomorph.addRight z).isClosedMap _ hK
    rw [plateU_indep hUz hUne hK' (plateau_shift h3) hg]

end IGBlueprint.Lib.N30_2FinB1
