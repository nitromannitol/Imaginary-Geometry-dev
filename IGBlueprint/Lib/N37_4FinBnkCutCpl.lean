import IGBlueprint.Lib.N37_4FinLawTwin

/-!
# Node 37.4, `CutStep`: twins from any coupling

`coupled_twins`: let `J` couple the sample in the domain with a field of the plane whose law is absolutely continuous, so that both fields agree
modulo the period in the window `O`. Then almost surely the grounded pair of the plane is a `Twin` in each window `V` compactly inside `O`,
and the first exits from `V` are the same. `exists_coupled`: such a coupling exists.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N29_8Prop
open IGBlueprint.Lib.N28_2Fin (exists_conditional_sample ratC discSheet)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {θ : Fin 2 → ℝ} {U V O : Window} {m : ℂ → ℝ}
  {h : Ω → Fld U} {γ : Ω → Fin 2 → Ray} {S : Fin 2 → PlaneField → Ray} {e : Fin 2 → PlaneField → PlaneRay}

/-- **The coupling.** -/
theorem exists_coupled (hp : p.good) (hU : properData U m) (hg : RayFamily (.proper U m) p P (fun _ => 0) θ h γ)
    (hne : (points O).Nonempty) (hO : insideCompactly O U) :
    ∃ J : Measure (Ω × PlaneField), IsProbabilityMeasure J ∧ J.map Prod.fst = P ∧ J.map Prod.snd ≪ plaw p ∧
      (∀ q : Ω × PlaneField → Prop, (∀ᵐ z ∂J, q z) → ∀ᵐ x ∂P, ∃ g, q (x, g)) ∧
      ∀ᵐ z ∂J, ∃ N : ℤ, restrictField O (h z.1) = shift (restrictField O z.2) (N * p.r) := by
  obtain ⟨-, hP, hh, hs, -⟩ := hg
  have hUt := hU.2.2.2.1
  have hh' : HasLawOn P h (gffLaw U m) :=
    ⟨hh.1, hh.2.trans (ite_eq_right hUt : (Background.proper U m).law = gffLaw U m)⟩
  have hOU : O ≤ U := subset_closure.trans hO.2
  have := isProb_plaw hp
  have hac : P.map (fun x => pfp p O (h x)) ≪ (plaw p).map (pfp p O) := by
    have h1 := pfp_ac hp hU.1 hU.2.2.2.2 hO hne
    rw [← hh'.2, AEMeasurable.map_map_of_aemeasurable (measurable_pfp hp hne hOU).aemeasurable hh'.1] at h1
    exact h1
  obtain ⟨J, hJ, hJ1, hJ2, hJe, hJx, -⟩ := exists_conditional_sample P (plaw p)
    ((measurable_pfp hp hne hOU).comp_aemeasurable hh'.1) (measurable_pfp hp hne le_top) hac
  exact ⟨J, hJ, hJ1, hJ2, hJx, hJe.mono fun z hz => fields_rel hp hne hz⟩

/-- **The twins of a coupling** `J`, after a measurable change `D` of the sample. -/
theorem coupled_twins (hpl : Pl p θ S e) (hp : p.good) (hk : p.q < 4)
    (hU : properData U m) (hg : RayFamily (.proper U m) p P (fun _ => 0) θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) (hab : Pr V O) (hO : insideCompactly O U)
    {J : Measure (Ω × PlaneField)} [IsProbabilityMeasure J] {D : Ω × PlaneField → Ω × PlaneField} (hD : Measurable D)
    (hJ1 : (J.map D).map Prod.fst = P) (hJ2 : (J.map D).map Prod.snd ≪ plaw p)
    (hJe : ∀ᵐ z ∂J, ∃ N : ℤ, restrictField O (h (D z).1) = shift (restrictField O (D z).2) (N * p.r)) :
    ∀ᵐ z ∂J, N28_2Fin.Fine U (γ (D z).1 0) ∧ Same U V (γ (D z).1 0) (e 0 (D z).2).η ∧ ∃ M,
      Twin p (θ 0) (θ 1) (h (D z).1) (γ (D z).1 0) (γ (D z).1 1) V (e 0 (D z).2)
        ((S 0 (D z).2).companion (S 1 (D z).2)) ((S 0 (D z).2).groundField p (D z).2) M := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := J) hD.aemeasurable).2 inferInstance
  obtain ⟨-, hP, hh, hs, -⟩ := hg
  have hUt := hU.2.2.2.1
  have hh' : HasLawOn P h (gffLaw U m) :=
    ⟨hh.1, hh.2.trans (ite_eq_right hUt : (Background.proper U m).law = gffLaw U m)⟩
  obtain ⟨G, hG⟩ := exists_reads hp (planeGraph_of @N27_5Closed.n27_5 N28_2Proof.n28_2 hp hk) hab
  have hσ : p.σ ≠ 0 := fun h0 => by rw [h0, div_zero] at hd; exact absurd (hd.1.trans hd.2) (lt_irrefl _)
  have hOU : O ≤ U := subset_closure.trans hO.2
  have hVO : V ≤ O := subset_closure.trans hab.2.2.2.1.2
  have hf1 := proper_facts hp hk hU hs hab hO hG
  rw [← hJ1] at hf1
  have hf2 : ∀ᵐ g ∂plaw p, ∀ i, G (reduceField p.r (restrictField O (moveField ⊤ 0 (θ i * p.σ) g))) =
      (e i g).exitPath V := ae_all_iff.2 fun i => hG.plane hp (hpl.law i)
  have hrule : ∀ᵐ z ∂J.map D, ∀ (N : ℤ) (i : Fin 2) (q : (ℚ × ℚ) × ℚ) (M : ℤ), 0 < (q.2 : ℝ) →
      (0 : ℂ) ∉ Metric.ball (ratC q.1) (q.2 : ℝ) → rb q ≤ U →
        (discSheet 0 (ratC q.1) M).field (rb q) p (shift (h z.1) (-(N * p.r))) =
        (discSheet 0 (ratC q.1) M).field (rb q) p z.2 → ∀ (m n : ℤ) (s t : ℝ),
        (Passage.fromRay U 0 (γ z.1 i) p (θ i + N * p.r / p.σ) m).freshAt (Passage.fromRay ⊤ 0 (S i z.2) p (θ i) n) s t →
        (Passage.fromRay U 0 (γ z.1 i) p (θ i + N * p.r / p.σ) m).pos s ∈ points (rb q) →
        (discSheet 0 (ratC q.1) M).marked U (γ z.1 i) s m → (discSheet 0 (ratC q.1) M).marked ⊤ (S i z.2) t n →
          LocalRule p.q (fun _ => univ) ((discSheet 0 (ratC q.1) M).field (rb q) p (shift (h z.1) (-(N * p.r))))
            (Passage.fromRay U 0 (γ z.1 i) p (θ i + N * p.r / p.σ) m) (Passage.fromRay ⊤ 0 (S i z.2) p (θ i) n) s t := by
    rw [ae_all_iff]; intro N
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro q
    rw [ae_all_iff]; intro M
    by_cases hc : 0 < (q.2 : ℝ) ∧ (0 : ℂ) ∉ Metric.ball (ratC q.1) (q.2 : ℝ) ∧ rb q ≤ U
    · exact (rule_coupled @N27_5Closed.n27_5 hp hk hU hh' (hs i) (hpl.sample i) (by field_simp) hJ1 hJ2 q M hc.1 hc.2.1 hc.2.2).mono
        fun _ hz _ _ _ => hz
    · exact ae_of_all _ fun _ h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
  have hD' := hD.aemeasurable (μ := J)
  filter_upwards [hJe, ae_of_ae_map hD' (ae_of_ae_map measurable_fst.aemeasurable hf1),
    ae_of_ae_map hD' (ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le hpl.ok)),
    ae_of_ae_map hD' (ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le hf2)), ae_of_ae_map hD' hrule] with z ⟨N, hN⟩ hz2 ⟨n, hok⟩ hz4 hz5
  have hV' : insideCompactly V (around U 0) := by
    rw [N25_6Fin.around_zero]; exact ⟨hab.2.2.2.1.1, hab.2.2.2.1.2.trans hOU⟩
  have hsame : ∀ i, Same (around U 0) V (γ (D z).1 i) (e i (D z).2).η := fun i => by
    refine same_of_exit (hz2 i).1 (hz2 i).2.1 hab.1 hV' (hok.nice i) ?_
    rw [← (hz2 i).2.2, ← hz4 i, read_same hOU hN]
  refine ⟨by have := (hz2 0).2.1; rwa [N25_6Fin.around_zero] at this, by have := hsame 0; rwa [N25_6Fin.around_zero] at this, _,
    twin_of (N := N) hok (fun i => (hz2 i).2.1) hOU hVO ?_ hsame fun i T hT he hTV => ?_⟩
  · rw [hN, N29_12Fin.restrict_shift le_top]
  · have hfi : N28_2Fin.Fine (around ⊤ 0) (S i (D z).2) := by
      rw [hok.ray i, around_top rfl]; exact fine_plane (hok.nice i) _
    have h1 := turns_eq (p := p) (θ := θ i) (θ' := θ i + N * p.r / p.σ) (N := N) (W := O) (T := T)
      (N21_2.seed_r_pos hp) (by field_simp) (hz2 i).2.1 hfi hT
      (by rw [hok.ray i, around_top rfl]; exact alive_plane (hok.fine i) _ T)
      (fun t ht => by rw [hok.ray i, around_top rfl, posAt_plane (hok.fine i)]; exact he t ht)
      (fun t ht => hVO (hTV t ht)) (fun q M hq h0 hqO m' n' s t => hz5 N i q M hq h0 (hqO.trans hOU)
        (field_congr hqO hOU le_top hN) m' n' s t)
    rwa [around_top rfl] at h1

/-- **The first ray of a twin until the exit from the window**: it is the same for each twin. -/
theorem fst_eq_of_same {x y : Ray} {θ₀ φ : ℝ} {f : Fld U} {a e₀ : PlaneRay} {B : Ray} {g : PlaneField} {M : ℤ} {T : ℝ}
    (hx : N28_2Fin.Fine U x) (hs : Same U V x a.η) (ha : Continuous a.η) (tw : Twin p θ₀ φ f x y V e₀ B g M) (h1 : ∀ u < T, e₀.η u ∈ points V) (h2 : e₀.η T ∉ points V) :
    (∀ t ≤ T, e₀.η t = a.η t) ∧ a.η T ∉ points V ∧ ∀ t < T, a.η t ∈ points V := by
  have h0 : around U 0 = U := N25_6Fin.around_zero U
  obtain ⟨τ, hτ, s1, s2, s3⟩ := hs
  have hc : Continuous e₀.η := by
    have h3 : e₀.η = fun t => Complex.exp (e₀.tipLog t) := funext fun t => (tw.fine.exp t).symm
    rw [h3]; exact Complex.continuous_exp.comp tw.fine.cont
  have k1 : ∀ t < τ, e₀.η t = a.η t := fun t ht => by
    have hT : t ∈ Alive U x := N28_2Fin.low_alive hτ ht.le
    have c := (tw.fst t (by rw [h0]; exact hT) (by
      intro u hu; rw [h0, exp_line hx (N28_2Fin.low_alive hT hu)]; exact s3 u (hu.trans_lt ht)) 0).pos t le_rfl
    rw [h0, (N29_7Fin.sheet_line tw.fine p θ₀ 0).2.1] at c
    have c1 := congrArg Complex.exp c
    rw [Complex.exp_sub, exp_line hx hT, exp_tn, div_one] at c1
    have c2 : Complex.exp (deck 0 (e₀.tipLog t)) = e₀.η t := by rw [N29_1.exp_deck, tw.fine.exp]
    rw [← c2, s1 t ht.le]; exact c1
  have k2 : ∀ t ≤ τ, e₀.η t = a.η t := fun t ht => by
    have h3 : closure (Iio τ) ⊆ {t | e₀.η t = a.η t} := closure_minimal (fun t ht => k1 t ht) (isClosed_eq hc ha)
    rw [closure_Iio] at h3
    exact h3 ht
  have k3 : τ = T := by
    rcases lt_trichotomy τ T with h | h | h
    · exact absurd (h1 τ h) (by rw [k2 τ le_rfl, s1 τ le_rfl]; exact s2)
    · exact h
    · exact absurd (by rw [k2 T h.le, s1 T h.le]; exact s3 T h) h2
  subst k3
  exact ⟨k2, by rw [s1 τ le_rfl]; exact s2, fun t ht => by rw [s1 t ht.le]; exact s3 t ht⟩

end IGBlueprint.Lib.N37_4Fin
