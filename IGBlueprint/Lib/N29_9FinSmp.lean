import IGBlueprint.Lib.N29_8PlaneStd

/-!
# Node 29.9: samples of three rays

`Smp3`: the canonical rays of a sample of three conical rays with their integers. `Smp3.pair`: two of the three rays are
a sample `Smp` of 29.8. `exists_smp3`: every sample has this form. `exists_std3`: the field, the three canonical rays and
the three integers, on their own standard Borel space, form again such a sample.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_9Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 3 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 3 → Ray} {e : Ω → Fin 3 → PlaneRay} {j : Ω → Fin 3 → ℤ}

/-- **Two rays of a family of three rays.** -/
theorem family_sub (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ) {s : Fin 2 → Fin 3}
    (hs : Function.Injective s) : conicPair p P (θ ∘ s) h (fun x i => γ x (s i)) := by
  obtain ⟨h1, h2, h3, h4, K, hK, hi⟩ := hg
  have hφ : Measurable fun (z : Fin 3 → Ray) (i : Fin 2) => z (s i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (s i)
  refine ⟨h1, h2, h3, fun i => h4 (s i), _, N73_1Fin.given_map_right hK hφ, ?_⟩
  filter_upwards [hi, hK.2.2.2.1] with x h5 h6
  have h7 := h5.precomp hs
  have : IsProbabilityMeasure ((K x).map fun (z : Fin 3 → Ray) (i : Fin 2) => z (s i)) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 inferInstance
  have hm1 : ∀ i : Fin 2, AEMeasurable ((fun (i : Fin 3) (z : Fin 3 → Ray) => z i) (s i)) (K x) := fun i =>
    (measurable_pi_apply (s i)).aemeasurable
  refine (iIndepFun_iff_map_fun_eq_pi_map fun i => (measurable_pi_apply i).aemeasurable).2 ?_
  have h8 := (iIndepFun_iff_map_fun_eq_pi_map (f := fun (i : Fin 2) (z : Fin 3 → Ray) => z (s i)) hm1).1 h7
  rw [Measure.map_map (measurable_pi_iff.2 fun i => measurable_pi_apply i) hφ]
  refine h8.trans (congrArg Measure.pi (funext fun i => ?_))
  exact (Measure.map_map (measurable_pi_apply i) hφ).symm

/-- The pair of a canonical ray and the reduced field in its frame. -/
def frm3 (p : Seed) (θ : Fin 3 → ℝ) (h : Ω → PlaneField) (e : Ω → Fin 3 → PlaneRay) (k : Fin 3) (x : Ω) : PlanePair p :=
  (e x k, reduceField p.r (moveField ⊤ 0 (θ k * p.σ) (h x)))

/-- A sample of three rays with canonical rays and integers. -/
structure Smp3 (P : Measure Ω) (p : Seed) (θ : Fin 3 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 3 → Ray)
    (e : Ω → Fin 3 → PlaneRay) (j : Ω → Fin 3 → ℤ) : Prop where
  good : p.good
  lt : p.q < 4
  fam : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ
  law : ∀ k, HasLawOn P (frm3 p θ h e k) (entrance p)
  nice : ∀ᵐ x ∂P, ∀ k, Nice (e x k) ∧ Fine (e x k)
  int : ∀ k, AEMeasurable (fun x => j x k) P
  al : ∀ᵐ x ∂P, ∀ k, ((e x k).addIndex (j x k)).aligned p (moveField ⊤ 0 (θ k * p.σ) (h x))
  seq : ∀ᵐ x ∂P, ∀ k, γ x k = ((e x k).addIndex (j x k)).sequence

theorem Smp3.meas_e (S : Smp3 P p θ h γ e j) (k : Fin 3) : AEMeasurable (fun x => e x k) P :=
  measurable_fst.comp_aemeasurable (S.law k).1

/-- Two rays of a sample of three rays. -/
theorem Smp3.pair (S : Smp3 P p θ h γ e j) {s : Fin 2 → Fin 3} (hs : Function.Injective s) :
    Smp P p (θ ∘ s) h (fun x i => γ x (s i)) (fun x i => e x (s i)) (fun x i => j x (s i)) :=
  ⟨S.good, S.lt, family_sub S.fam hs, fun k => S.law (s k), S.nice.mono fun _ hx k => hx (s k), fun k => S.int (s k),
    S.al.mono fun _ hx k => hx (s k), S.seq.mono fun _ hx k => hx (s k)⟩

theorem exists_smp3 (hp : p.good) (hk : p.q < 4) (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ) :
    ∃ e j, Smp3 P p θ h γ e j := by
  have hs : ∀ k : Fin 3, Function.Injective ![k, k + 1] := by decide
  choose e j S using fun k => exists_smp hp hk (family_sub hg (hs k))
  exact ⟨fun x k => e k x 0, fun x k => j k x 0, hp, hk, hg, fun k => (S k).law 0,
    ae_all_iff.2 fun k => (S k).nice.mono fun x hx => hx 0, fun k => (S k).int 0,
    ae_all_iff.2 fun k => (S k).al.mono fun x hx => hx 0, ae_all_iff.2 fun k => (S k).seq.mono fun x hx => hx 0⟩

/-- The space of a sample: the field, the canonical rays and the integers. -/
abbrev Wld3 := PlaneField × (Fin 3 → PlaneRay) × (Fin 3 → ℤ)

instance : MeasurableSpace (Fin 3 → ℤ) := MeasurableSpace.pi

/-- The canonical rays and the integers on the space of the sample. -/
def we3 (ω : Wld3) : Fin 3 → PlaneRay := ω.2.1
def wj3 (ω : Wld3) : Fin 3 → ℤ := ω.2.2

theorem measurable_we3 (i : Fin 3) : Measurable fun ω : Wld3 => we3 ω i :=
  (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)

theorem measurable_wj3 (i : Fin 3) : Measurable fun ω : Wld3 => wj3 ω i :=
  (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)

theorem measurable_move3 (i : Fin 3) : Measurable fun g : PlaneField => moveField ⊤ 0 (θ i * p.σ) g :=
  measurable_seenField (p := p) (θ := fun _ => θ i) 0

/-- **The sample on a standard space.** -/
theorem exists_std3 (S : Smp3 P p θ h γ e j) :
    ∃ (R : Ω → Wld3) (γ' : Wld3 → Fin 3 → Ray), Measurable R ∧ (∀ᵐ x ∂P, R x = (h x, e x, j x)) ∧
      StdAe (P.map R) ∧ Smp3 (P.map R) p θ Prod.fst γ' we3 wj3 := by
  have hp := S.good
  have hk := S.lt
  obtain ⟨hfit, hP, hh, hsam, hind⟩ := S.fam
  have hem : ∀ i, AEMeasurable (fun x => e x i) P := S.meas_e
  have hhm : AEMeasurable (β := PlaneField) h P := hh.1
  set R : Ω → Wld3 := fun x => (hhm.mk h x, fun i => (hem i).mk _ x, fun i => (S.int i).mk _ x) with hR
  have hRm : Measurable R := hhm.measurable_mk.prodMk ((measurable_pi_iff.2 fun i => (hem i).measurable_mk).prodMk
    (measurable_pi_iff.2 fun i => (S.int i).measurable_mk))
  have hRe : ∀ᵐ x ∂P, R x = (h x, e x, j x) := by
    filter_upwards [hhm.ae_eq_mk, ae_all_iff.2 fun i => (hem i).ae_eq_mk, ae_all_iff.2 fun i => (S.int i).ae_eq_mk]
      with x h1 h2 h3
    exact Prod.ext h1.symm (Prod.ext (funext fun i => (h2 i).symm) (funext fun i => (h3 i).symm))
  have hmapF : ∀ {E : Type} [MeasurableSpace E] {f : Wld3 → E}, Measurable f →
      (P.map R).map f = P.map fun x => f (h x, e x, j x) := by
    intro E _ f hf
    rw [Measure.map_map hf hRm]
    exact Measure.map_congr (hRe.mono fun x hx => congrArg f hx)
  have hm : ∀ i, Measurable (frm3 p θ Prod.fst we3 i) := fun i =>
    (measurable_we3 i).prodMk ((measurable_reduceField p.r).comp ((measurable_move3 (p := p) (θ := θ) i).comp measurable_fst))
  have hl : ∀ i, (P.map R).map (frm3 p θ Prod.fst we3 i) = entrance p := fun i => by
    rw [hmapF (hm i)]; exact (S.law i).2
  have hray : ∀ i, (P.map R).map (fun ω => we3 ω i) = p.rayLaw := fun i => by
    rw [← N24_5.Closed.map_fst_entrance hp, ← hl i, Measure.map_map measurable_fst (hm i)]; rfl
  have hP' : IsProbabilityMeasure (P.map R) := (Measure.isProbabilityMeasure_map_iff hRm.aemeasurable).2 hP
  have hae : ∀ (i : Fin 3) {Q : PlaneRay → Prop}, (∀ᵐ a ∂p.rayLaw, Q a) → ∀ᵐ ω ∂P.map R, Q (we3 ω i) := by
    intro i Q hQ
    rw [← hray i] at hQ
    exact ae_of_ae_map (measurable_we3 i).aemeasurable hQ
  have hN := ae_ray_nice hp hk
  have hstd : StdAe (P.map R) := by
    have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
    refine ⟨PlaneField × (Fin 3 → RayPath) × (Fin 3 → ℤ), inferInstance, inferInstance,
      fun ω => (ω.1, fun i => rayCode (we3 ω i), wj3 ω), fun s => (s.1, fun i => rayDecode (s.2.1 i), s.2.2), ?_, ?_, ?_⟩
    · exact measurable_fst.prodMk ((measurable_pi_iff.2 fun i =>
        measurable_rayCode.comp (measurable_we3 i)).prodMk (measurable_snd.comp measurable_snd))
    · exact measurable_fst.prodMk ((measurable_pi_iff.2 fun i =>
        measurable_rayDecode.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp measurable_snd))
    · filter_upwards [ae_all_iff.2 fun i => hae i hN] with ω hω
      exact Prod.ext rfl (Prod.ext (funext fun i => rayDecode_rayCode (hω i).1.full.st.1) rfl)
  have hgc : ∀ᵐ a ∂p.rayLaw, a.generated ∧ Continuous a.X := hN.mono fun a ha => ⟨ha.2.gen, ha.1.full.st.1.2.2⟩
  have hsel := fun i => N29_2.exists_measurable_alignedSequence (P := P.map R) hp (fun ω : Wld3 => we3 ω i)
    (fun ω => moveField ⊤ 0 (θ i * p.σ) ω.1) (measurable_we3 i) ((measurable_move3 (p := p) (θ := θ) i).comp measurable_fst) (hae i hgc)
  choose T hTm hT using hsel
  obtain ⟨J, hJm, hJ⟩ := N29_2.exists_measurable_alignedIndex hp
  -- the integers of the sample are the measurable ones
  have hjJ : ∀ᵐ ω ∂P.map R, ∀ i, J (we3 ω i, moveField ⊤ 0 (θ i * p.σ) ω.1) = wj3 ω i := by
    refine ae_all_iff.2 fun i => ?_
    have hms : MeasurableSet {ω : Wld3 | J (we3 ω i, moveField ⊤ 0 (θ i * p.σ) ω.1) = wj3 ω i} :=
      measurableSet_eq_fun (hJm.comp ((measurable_we3 i).prodMk ((measurable_move3 (p := p) (θ := θ) i).comp measurable_fst)))
        (measurable_wj3 i)
    refine (ae_map_iff hRm.aemeasurable hms).2 ?_
    filter_upwards [hRe, S.al, S.nice] with x h1 h2 h3
    rw [h1]
    exact hJ _ _ (h3 i).2.gen _ (h2 i)
  have hal : ∀ᵐ ω ∂P.map R, ∀ i, ((we3 ω i).addIndex (wj3 ω i)).aligned p (moveField ⊤ 0 (θ i * p.σ) ω.1) := by
    refine ae_all_iff.2 fun i => ?_
    have h1 := N28_4Fin.ae_entrance_aligned hp
    rw [← hl i] at h1
    filter_upwards [ae_of_ae_map (hm i).aemeasurable h1, hjJ, hae i hN] with ω ⟨n, hn⟩ h3 h4
    obtain ⟨m, hm'⟩ := N25_1Fin.exists_turn_rep (N21_3Fin.r_pos hp) (moveField ⊤ 0 (θ i * p.σ) ω.1)
    have h5 : ((we3 ω i).addIndex (n + m)).aligned p (moveField ⊤ 0 (θ i * p.σ) ω.1) := by
      rw [hm']; exact aligned_add_int (N24_5Ray.atTip_of_generated h4.2.gen 0).1 hn m
    rw [← h3 i, hJ _ _ h4.2.gen _ h5]
    exact h5
  have hseq : ∀ᵐ ω ∂P.map R, ∀ i, T i ω = ((we3 ω i).addIndex (wj3 ω i)).sequence := by
    filter_upwards [ae_all_iff.2 hT, hal] with ω h1 h2 i
    exact h1 i _ (h2 i)
  refine ⟨R, fun ω i => T i ω, hRm, hRe, hstd, hp, hk, ⟨hfit, hP', ⟨measurable_fst.aemeasurable, ?_⟩, fun i => ?_, ?_⟩,
    fun i => ⟨(hm i).aemeasurable, hl i⟩, ae_all_iff.2 fun i => hae i hN, fun i => (measurable_wj3 i).aemeasurable, hal, hseq⟩
  · exact (hmapF (E := PlaneField) measurable_fst).trans hh.2
  · refine ⟨by rw [show (Background.plane p.r).U = ⊤ from rfl, points_top]; trivial, (hTm i).aemeasurable, ?_⟩
    rw [ite_eq_left (show (Background.plane p.r).U = ⊤ from rfl)]
    refine ⟨fun ω => we3 ω i, ⟨(hm i).aemeasurable, hl i⟩, ?_⟩
    filter_upwards [hal, hseq] with ω h1 h2
    exact ⟨_, h1 i, h2 i⟩
  · obtain ⟨K, hK, hK'⟩ := hind
    have hfst : (P.map R).map Prod.fst = Measure.map (β := PlaneField) h P := hmapF measurable_fst
    have hK2 : ∀ᵐ x ∂(P.map R).map Prod.fst, iIndepFun (fun (i : Fin 3) (z : Fin 3 → Ray) => z i) (K x) := by
      rw [hfst]; exact hK'
    refine ⟨K, ?_, hK2⟩
    refine (N9_4Fin.given_map hRm measurable_fst (measurable_pi_iff.2 hTm)).2 ?_
    refine N27_1Fin.given_congr (F := h) ?_ (hRe.mono fun x hx => by
      show h x = (R x).1
      rw [hx])
    refine N25_1Fin.given_congr hK ?_
    filter_upwards [S.seq, hRe, ae_of_ae_map hRm.aemeasurable hseq] with x h1 h2 h3
    funext i
    show γ x i = T i (R x)
    rw [h3 i, h1 i, h2]; rfl

end IGBlueprint.Lib.N29_9Fin
