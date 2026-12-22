import IGBlueprint.Lib.N25_1FinAsm
import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.N30_2Ker
import IGBlueprint.S21Entrance
import IGBlueprint.S22

/-!
# Node 30.2: the mean of a schedule and the mean after one more schedule

`compare`: for one mean `M` of the field given a schedule `s`, and every further schedule `s₁` of the same rays,
there are a σ-algebra which contains the record of `s₁` and a mean `M'` of the field off both observed sets,
and `M' = M` wherever the observed set of `s₁` is part of the one of `s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal

namespace IGBlueprint.Lib.N30_2Fin

open IGBlueprint N22_1Fin N25_1Fin LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovGerm InteractingSLE.Sobolev

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {b : Background} {h : Ω → Fld b.U} {r : ℝ}

/-- The sealed node 21.2. -/
theorem h21 : H21 := fun p hp => IGBlueprint.n21_2 p hp

/-- The sealed node 22.1. -/
theorem h22 : H22 := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU

theorem measurable_inf_window : Measurable fun q : Window × Window => q.1 ⊓ q.2 := by
  refine measurable_generateFrom fun B hB => ?_
  obtain ⟨U, hU, rfl⟩ := hB
  have e : (fun q : Window × Window => q.1 ⊓ q.2) ⁻¹' {V : Window | (U \ points V).Nonempty} =
      (Prod.fst ⁻¹' {V : Window | (U \ points V).Nonempty}) ∪
        (Prod.snd ⁻¹' {V : Window | (U \ points V).Nonempty}) := by
    ext q
    simp only [mem_preimage, mem_ofPred_eq, mem_union]
    have h1 : U \ points (q.1 ⊓ q.2) = (U \ points q.1) ∪ (U \ points q.2) := by
      rw [show points (q.1 ⊓ q.2) = points q.1 ∩ points q.2 from rfl, sdiff_inter]
    rw [h1, union_nonempty]
  have hm : MeasurableSet {V : Window | (U \ points V).Nonempty} :=
    MeasurableSpace.measurableSet_generateFrom ⟨U, hU, rfl⟩
  rw [e]
  exact (measurable_fst hm).union (measurable_snd hm)

/-- Events of two records on an event known with both. -/
theorem known_two {E₁ E₂ : Type} [MeasurableSpace E₁] [MeasurableSpace E₂] {D₁ D₂ : Set Ω} {Z₁ : Ω → E₁}
    {Z₂ : Ω → E₂} (h1 : ∀ B, MeasurableSet B → Known P G {x | x ∈ D₁ ∧ Z₁ x ∈ B})
    (h2 : ∀ B, MeasurableSet B → Known P G {x | x ∈ D₂ ∧ Z₂ x ∈ B}) {B : Set (E₁ × E₂)}
    (hB : MeasurableSet B) : Known P G {x | (x ∈ D₁ ∧ x ∈ D₂) ∧ (Z₁ x, Z₂ x) ∈ B} := by
  have hD : Known P G {x | x ∈ D₁ ∧ x ∈ D₂} := by
    refine N25_1Fin.known_congr (ae_of_all _ fun x => ?_) (known_inter (h1 univ .univ) (h2 univ .univ))
    simp
  induction B, hB using MeasurableSpace.induction_on_inter (generateFrom_prod (α := E₁) (β := E₂)).symm isPiSystem_prod with
  | empty => exact ⟨∅, @MeasurableSet.empty _ G, ae_of_all _ fun x => by simp⟩
  | basic t ht =>
    obtain ⟨B₁, hB₁, B₂, hB₂, rfl⟩ := ht
    refine N25_1Fin.known_congr (ae_of_all _ fun x => ?_) (known_inter (h1 B₁ hB₁) (h2 B₂ hB₂))
    simp only [mem_ofPred_eq, mem_prod, mem_inter_iff]
    tauto
  | compl t _ ih =>
    have h3 : MeasurableSet[Com G P] {x | (x ∈ D₁ ∧ x ∈ D₂) ∧ (Z₁ x, Z₂ x) ∈ t} := ih
    have h4 : MeasurableSet[Com G P] {x | x ∈ D₁ ∧ x ∈ D₂} := hD
    refine N25_1Fin.known_congr (ae_of_all _ fun x => ?_)
      (@MeasurableSet.inter _ (Com G P) _ _ h4 (@MeasurableSet.compl _ _ (Com G P) h3))
    simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff]
    tauto
  | iUnion f _ _ ih =>
    have h3 : ∀ i, MeasurableSet[Com G P] {x | (x ∈ D₁ ∧ x ∈ D₂) ∧ (Z₁ x, Z₂ x) ∈ f i} := ih
    refine N25_1Fin.known_congr (ae_of_all _ fun x => ?_) (@MeasurableSet.iUnion _ _ (Com G P) _ _ h3)
    simp only [mem_ofPred_eq, mem_iUnion]
    tauto

theorem known_inf {E₁ E₂ : Type} [MeasurableSpace E₁] [MeasurableSpace E₂] {A₁ A : Ω → Window} {O : Window}
    {Z₁ : Ω → E₁} {Z₂ : Ω → E₂}
    (h1 : ∀ B, MeasurableSet B → Known P G {x | points b.U \ points (A₁ x) ⊆ points O ∧ Z₁ x ∈ B})
    (h2 : ∀ B, MeasurableSet B → Known P G {x | points b.U \ points (A x) ⊆ points O ∧ Z₂ x ∈ B})
    {B : Set (E₁ × E₂)} (hB : MeasurableSet B) :
    Known P G {x | b.wall (A₁ x ⊓ A x) ⊆ points O ∧ (Z₁ x, Z₂ x) ∈ B} := by
  have h3 := known_two (D₁ := {x | points b.U \ points (A₁ x) ⊆ points O})
    (D₂ := {x | points b.U \ points (A x) ⊆ points O}) h1 h2 hB
  refine N25_1Fin.known_congr (ae_of_all _ fun x => ?_) h3
  have e : b.wall (A₁ x ⊓ A x) = (points b.U \ points (A₁ x)) ∪ (points b.U \ points (A x)) := by
    show points b.U \ (points _ ∩ points _) = _
    rw [sdiff_inter]
  simp only [mem_ofPred_eq, e, union_subset_iff]

variable {n l l₁ : ℕ} {z : Fin n → ℂ} {θ : Fin n → ℝ} {γ : Ω → Fin n → Ray} {s : Ω → Schedule n l}
  {s₁ : Ω → Schedule n l₁} {p : Seed}

/-- **The survey of two schedules of the same rays.** -/
theorem srv_two [IsProbabilityMeasure P] (hp : p.good) (hf : RayFamily b p P z θ h γ) (hh : Measurable h)
    (ha₁ : Schedule.adapted b.U z P γ s₁ .all) (ha : Schedule.adapted b.U z P γ s .all) :
    Srv b P h (fun x => (Schedule.record b.U z (γ x) (s₁ x) .all, Schedule.record b.U z (γ x) (s x) .all))
      fun x => Schedule.outside b.U z (γ x) (s₁ x) ⊓ Schedule.outside b.U z (γ x) (s x) := by
  have hrg := ae_rg h21 h22 hp hf
  obtain ⟨hm₁, f₁, hf₁, he₁⟩ := recovers_record hrg ha₁ .all
  obtain ⟨hm₂, f₂, hf₂, he₂⟩ := recovers_record hrg ha .all
  refine ⟨⟨hm₁.prodMk hm₂, fun q => f₁ q.1 ⊓ f₂ q.2,
    measurable_inf_window.comp ((hf₁.comp measurable_fst).prodMk (hf₂.comp measurable_snd)), ?_⟩, fun O hO => ?_⟩
  · filter_upwards [he₁, he₂] with x h1 h2
    rw [h1, h2]
  obtain ⟨N, L, W, hN, hL, hW⟩ := exists_local h21 h22 hp hf hh hO
  have key₁ := fun (B : Set (Reports n)) (hB : MeasurableSet B) =>
    known_wall (mΩ := mΩ) (L := L) hrg (fun i => (hf.2.2.2.1 i).1) hN (fun i hi => (hW i hi).1)
      (fun i hi k => inside_around hO ((hW i hi).1.cpt k) ((hW i hi).1.sub k))
      (fun i hi => (hW i hi).2) ha₁ hB
  have key₂ := fun (B : Set (Reports n)) (hB : MeasurableSet B) =>
    known_wall (mΩ := mΩ) (L := L) hrg (fun i => (hf.2.2.2.1 i).1) hN (fun i hi => (hW i hi).1)
      (fun i hi k => inside_around hO ((hW i hi).1.cpt k) ((hW i hi).1.sub k))
      (fun i hi => (hW i hi).2) ha hB
  refine ⟨L, hL, fun B hB => ?_⟩
  exact known_inf (mΩ := mΩ) (P := P) (G := L) key₁ key₂ hB

/-- The residual field only sees the unseen set. -/
theorem resid_local [IsProbabilityMeasure P] {E E' : Type} [MeasurableSpace E] [MeasurableSpace E'] {F : Fd b P h r}
    {Z : Ω → E} {Z' : Ω → E'} {A A' : Ω → Window} {N N' : TestC → Ω → ℝ} (hN : Resid F Z A N)
    (hN' : Resid F Z' A' N') (hr : Reg b P A) (hr' : Reg b P A') (φ : TestC) :
    ∀ᵐ x ∂P, A' x = A x → N' φ x = N φ x := by
  obtain ⟨k, hk, h1⟩ := hN.tendsto hr φ
  obtain ⟨k', hk', h2⟩ := CG.subseq_zero germ_le (fun j => hN'.diff φ (k j)) (by
    filter_upwards [tendsto_var hr' φ] with x hx
    simpa using (tendsto_const_nhds (x := greenCov (points (A' x)) φ φ)).sub (hx.comp hk.tendsto_atTop))
  filter_upwards [h1, h2] with x h3 h4 hA
  have h5 : Tendsto (fun j => res F A' φ (k (k' j)) x) atTop (𝓝 (N' φ x)) := by
    simpa using (tendsto_const_nhds (x := N' φ x)).sub h4
  refine tendsto_nhds_unique h5 ((h3.comp hk'.tendsto_atTop).congr fun j => ?_)
  show res F A φ (k (k' j)) x = res F A' φ (k (k' j)) x
  simp only [res, hA]

theorem reg_inf {A₁ A : Ω → Window} (h₁ : Reg b P A₁) : Reg b P fun x => A₁ x ⊓ A x :=
  ⟨h₁.le.mono fun _ hx => inf_le_left.trans hx, h₁.adm.mono fun _ hx => N26_1Fin.adm_mono hx inf_le_left⟩

/-- The mean from the residual field. -/
theorem exists_mean_of [IsProbabilityMeasure P] {E : Type} [MeasurableSpace E] {F : Fd b P h r} {Z : Ω → E}
    {A : Ω → Window} {N : TestC → Ω → ℝ} (hb : Fits b r) (hN : Resid F Z A N) (hr : Reg b P A)
    (hR : Recovers P Z A) : ∃ M : Ω → Fld b.U, AEMeasurable M P ∧
      (∀ φ, ∀ᵐ x ∂P, M x φ = h x φ - N (extC b.U φ) x) ∧ GermMean b P h Z A M := by
  obtain ⟨M, hMm, hM⟩ : ∃ M : Ω → Fld b.U, AEMeasurable M P ∧
      ∀ φ, ∀ᵐ x ∂P, M x φ = h x φ - N (extC b.U φ) x := by
    rcases id hb with ⟨-, h0⟩ | ⟨-, -, hU⟩
    · exact exists_M_proper hN hr hR h0
    · exact exists_M_plane hN hr hR hU
  exact ⟨M, hMm, hM, germMean_of hb hN hr hR hMm hM hR ⟨id, measurable_id, ae_of_all _ fun _ => rfl⟩⟩

theorem compare_meas [IsProbabilityMeasure P] (hp : p.good) (hf : RayFamily b p P z θ h γ) (hh : Measurable h)
    (ha : Schedule.adapted b.U z P γ s .all) (hpos : ∀ᵐ x ∂P, Schedule.positive (s x)) :
    ∃ M : Ω → Fld b.U, GermMean b P h (fun x => Schedule.record b.U z (γ x) (s x) .all)
        (fun x => Schedule.outside b.U z (γ x) (s x)) M ∧
      ∀ {l₁ : ℕ} (s₁ : Ω → Schedule n l₁), Schedule.adapted b.U z P γ s₁ .all →
        (∀ᵐ x ∂P, Schedule.positive (s₁ x)) →
        ∃ (G : MeasurableSpace Ω) (M' : Ω → Fld b.U), letI := mΩ; G ≤ mΩ ∧
          readSigma P (fun x => Schedule.record b.U z (γ x) (s₁ x) .all) ≤ G ∧
          SplitMean b P G h (fun x => Schedule.outside b.U z (γ x) (s₁ x) ⊓ Schedule.outside b.U z (γ x) (s x)) M' ∧
          ∀ᵐ x ∂P, Schedule.outside b.U z (γ x) (s₁ x) ⊓ Schedule.outside b.U z (γ x) (s x) =
            Schedule.outside b.U z (γ x) (s x) → M' x = M x := by
  obtain ⟨r, ⟨F⟩, hb⟩ := exists_fd' hp hf.1 hh hf.2.2.1.2
  have sv := srv_of h21 h22 hp hf hh ha
  have hr := reg_outside h21 h22 hp hf hpos
  obtain ⟨N, hN⟩ := exists_residual F sv hr
  obtain ⟨M, hMm, hM, hgm⟩ := exists_mean_of hb hN hr sv.red
  refine ⟨M, hgm, fun s₁ ha₁ hpos₁ => ?_⟩
  have sv' := srv_two hp hf hh ha₁ ha
  have hr' := reg_inf (A := fun x => Schedule.outside b.U z (γ x) (s x)) (reg_outside h21 h22 hp hf hpos₁)
  obtain ⟨N', hN'⟩ := exists_residual F sv' hr'
  obtain ⟨M', hMm', hM', hgm'⟩ := exists_mean_of hb hN' hr' sv'.red
  refine ⟨_, M', germ_le, ?_, hgm'.1, ?_⟩
  · exact le_iInf fun k => N30_2Ker.readSigma_mono (f := fun q => q.1.1)
      (measurable_fst.comp measurable_fst) (ae_of_all _ fun _ => rfl)
  · have h1 : ∀ᵐ x ∂P, ∀ i : TestIdx b.U, Schedule.outside b.U z (γ x) (s₁ x) ⊓ Schedule.outside b.U z (γ x) (s x) =
        Schedule.outside b.U z (γ x) (s x) → M' x (testFam i) = M x (testFam i) := by
      refine ae_all_iff.2 fun i => ?_
      filter_upwards [hM (testFam i), hM' (testFam i), resid_local hN hN' hr hr' (extC b.U (testFam i))]
        with x h2 h3 h4 h5
      rw [h2, h3, h4 h5]
    filter_upwards [h1] with x h2 h3
    apply sub_eq_zero.1
    ext φ
    exact eq_zero_off_of_testFam (T := M' x - M x) (A := ∅) (by simp)
      (fun i _ => by change M' x (testFam i) - M x (testFam i) = 0; rw [h2 i h3, sub_self]) φ (by simp)

/-- **One more schedule.** -/
theorem compare (hp : p.good) (hf : RayFamily b p P z θ h γ)
    (ha : Schedule.adapted b.U z P γ s .all) (hpos : ∀ᵐ x ∂P, Schedule.positive (s x)) :
    ∃ M : Ω → Fld b.U, GermMean b P h (fun x => Schedule.record b.U z (γ x) (s x) .all)
        (fun x => Schedule.outside b.U z (γ x) (s x)) M ∧
      ∀ {l₁ : ℕ} (s₁ : Ω → Schedule n l₁), Schedule.adapted b.U z P γ s₁ .all →
        (∀ᵐ x ∂P, Schedule.positive (s₁ x)) →
        ∃ (G : MeasurableSpace Ω) (M' : Ω → Fld b.U), letI := mΩ; G ≤ mΩ ∧
          readSigma P (fun x => Schedule.record b.U z (γ x) (s₁ x) .all) ≤ G ∧
          SplitMean b P G h (fun x => Schedule.outside b.U z (γ x) (s₁ x) ⊓ Schedule.outside b.U z (γ x) (s x)) M' ∧
          ∀ᵐ x ∂P, Schedule.outside b.U z (γ x) (s₁ x) ⊓ Schedule.outside b.U z (γ x) (s x) =
            Schedule.outside b.U z (γ x) (s x) → M' x = M x := by
  have : IsProbabilityMeasure P := hf.2.1
  have hh : AEMeasurable h P := hf.2.2.1.1
  have he := hh.ae_eq_mk
  obtain ⟨M, ⟨hM₁, hM₂⟩, H⟩ := compare_meas hp (family_congr hf hh.ae_eq_mk) hh.measurable_mk ha hpos
  refine ⟨M, ⟨?_, splitMean_congr hh.ae_eq_mk hM₂⟩, fun s₁ ha₁ hpos₁ => ?_⟩
  · rw [germ_congr hh.ae_eq_mk]
    exact splitMean_congr hh.ae_eq_mk hM₁
  · obtain ⟨G, M', h1, h2, h3, h4⟩ := H s₁ ha₁ hpos₁
    exact ⟨G, M', h1, h2, splitMean_congr (mΩ := mΩ) he h3, h4⟩

end IGBlueprint.Lib.N30_2Fin
