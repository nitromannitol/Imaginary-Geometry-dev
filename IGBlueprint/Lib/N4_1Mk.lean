import IGBlueprint.Lib.N4_1Germ
import InteractingSLE.GFF.LocalSets.Prop32
import InteractingSLE.Frozen.Spec.existsUnique_isBoundedHarmonicExtension_forceBoundaryData

/-! # Node 4.1, the harmonic part of the exterior Markov decomposition (IG.tex 1481-1491)

The exterior basis of report 2315 is replaced by the Markov decomposition of the centered field
`h₀ = h − m` along an exterior open set `W ⊆ ℍ` (Leo's `exists_markovMap`, Proposition 3.1):
`h₀ = G h₀ + (h₀ − G h₀)`, where `G h₀` is the zero-boundary field of `W`.
* `markovCompl_local`: the harmonic part `h₀ − G h₀` is a function of the field near the cap
  (`N4_1Germ.exists_measurable_markovCompl_germ'`, for a cutoff `χ` whose `1 − χ` is
  supported, inside `ℍ`, in the middle image). Through the cap record (`capRead_id`) it is a
  function of the middle field.
* `exists_seq_factor_iSup`: countably many coordinates of a supremum of pull-backs.
* `extW K₀ = ℍ \ K₀`.

Laws: `paired_snd'` (the field marginal of `paired` is `w.field q`), copied from node 37.3's
`N37_3G1`, which is not below `S04Local`. The independence and the graph clause are in
`N4_1Ind`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N4_1

open IGBlueprint IGBlueprint.Lib.CurveBorel

/-! ### The field marginal of the paired law -/

theorem mean_spec' (k : ℝ) (w : Word) :
    InteractingSLE.IsBoundedHarmonicExtension (w.heights k) w.marks (w.mean k) := by
  obtain ⟨u, hu, -⟩ := InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
    k w.ρL w.ρR w.xL w.xR
  exact Classical.epsilon_spec (p := InteractingSLE.IsBoundedHarmonicExtension (w.heights k)
    w.marks) ⟨u, hu⟩

theorem locInt_mean' (k : ℝ) (w : Word) : LocallyIntegrableOn (w.mean k) (points hWin) := by
  have h := (mean_spec' k w).1
  exact ContinuousOn.locallyIntegrableOn (fun z hz => (h z hz).1.continuousAt.continuousWithinAt)
    QuantumZipper.isOpen_H.measurableSet

theorem hWin_adm' : LQGMetric.ZBAdmissible hWin := LQGMetric.zbAdmissible_of_subset_H subset_rfl

theorem map_eq_gffLaw' {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField}
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin)) (hG : GFF P h m) :
    P.map h = gffLaw hWin m := by
  obtain ⟨-, hh, hZ⟩ := (N25_2.gff_iff hm).1 hG
  obtain ⟨-, -, hZ'⟩ := (N25_2.gff_iff hm).1 (N25_2.gff_gffLaw hWin_adm' hm)
  have e1 := N25_2.map_eq_gffLaw_zero hWin_adm' hZ
  have e2 := N25_2.map_eq_gffLaw_zero hWin_adm' hZ'
  have hs := N25_2.measurable_sub_fld (W := hWin) (regular hWin m)
  have ha := N25_2.measurable_add_fld (W := hWin) (regular hWin m)
  have e3 : P.map (fun ω => h ω - regular hWin m) =
      (gffLaw hWin m).map (fun T => T - regular hWin m) := by
    rw [e1, ← e2]
    rfl
  calc P.map h = (P.map (fun ω => h ω - regular hWin m)).map (fun T => T + regular hWin m) := by
        rw [Measure.map_map (f := fun ω => h ω - regular hWin m) ha (hs.comp hh)]
        congr 1
        funext ω
        simp
    _ = ((gffLaw hWin m).map (fun T => T - regular hWin m)).map
          (fun T => T + regular hWin m) := by rw [e3]
    _ = gffLaw hWin m := by
        rw [Measure.map_map ha hs]
        have : ((fun T => T + regular hWin m) ∘ fun T => T - regular hWin m) = id := by
          funext T
          simp
        rw [this, Measure.map_id]

theorem coupled_snd' {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    (coupled k w).map Prod.snd = w.field k := by
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hP, ⟨-, hhm, hgff, -⟩, -⟩, -⟩, -, hlaw⟩ := coupled_spec hk hw
  have hG : GFF e.law h (w.mean k) := ⟨hP, hhm, hgff _ (mean_spec' k w)⟩
  rw [← hlaw, Measure.map_map measurable_snd (hXm.prodMk hhm)]
  exact map_eq_gffLaw' (locInt_mean' k w) hG

theorem paired_snd' {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    (paired k w).map Prod.snd = w.field k := by
  unfold paired
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
    (aemeasurable_pathPair hk hw)]
  exact coupled_snd' hk hw

/-! ### Countably many coordinates of a supremum of pull-backs -/

/-- A real function measurable for `⨆ i ∈ S, σ(f i)` is a Borel function of countably many
`f i`, `i ∈ S`. -/
theorem exists_seq_factor_iSup {Ω ι : Type*} (f : ι → Ω → ℝ) {S : Set ι} (hS : S.Nonempty)
    {Z : Ω → ℝ}
    (hZ : Measurable[⨆ i ∈ S, MeasurableSpace.comap (f i) inferInstance] Z) :
    ∃ (j : ℕ → ι), (∀ n, j n ∈ S) ∧ ∃ F₀ : (ℕ → ℝ) → ℝ, Measurable F₀ ∧
      ∀ ω, Z ω = F₀ fun n => f (j n) ω := by
  set m : S → MeasurableSpace Ω := fun i => MeasurableSpace.comap (f i) inferInstance
  have hsup : (⨆ i ∈ S, MeasurableSpace.comap (f i) inferInstance) = ⨆ i : S, m i := by
    rw [iSup_subtype']
  set T := MeasurableSpace.countableGeneratingSet ℝ
  have hT : ∀ t ∈ T, ∃ C : Set S, C.Countable ∧ MeasurableSet[⨆ i ∈ C, m i] (Z ⁻¹' t) := by
    intro t ht
    have hm : MeasurableSet[⨆ i : S, m i] (Z ⁻¹' t) := by
      rw [← hsup]
      exact hZ (MeasurableSpace.measurableSet_countableGeneratingSet ht)
    exact exists_countable_of_measurableSet_iSup hm
  choose! C hC hCm using hT
  obtain ⟨i₀, hi₀⟩ := hS
  set D : Set S := insert ⟨i₀, hi₀⟩ (⋃ t ∈ T, C t)
  have hD : D.Countable :=
    (MeasurableSpace.countable_countableGeneratingSet.biUnion fun t ht => hC t ht).insert _
  obtain ⟨φ, hφ⟩ := hD.exists_eq_range (insert_nonempty _ _)
  have hseq : MeasurableSpace.comap (fun ω (n : ℕ) => f (φ n) ω) MeasurableSpace.pi =
      ⨆ n : ℕ, m (φ n) := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    congr 1
    funext n
    rw [MeasurableSpace.comap_comp]
    rfl
  have hZm : Measurable[MeasurableSpace.comap (fun ω (n : ℕ) => f (φ n) ω)
      MeasurableSpace.pi] Z := by
    rw [measurable_iff_comap_le,
      ← congrArg (MeasurableSpace.comap Z) (MeasurableSpace.generateFrom_countableGeneratingSet
        (α := ℝ)), MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [hseq]
    refine (iSup₂_le fun ψ hψ => ?_ : (⨆ ψ ∈ C t, m ψ) ≤ _) _ (hCm t ht)
    have hψD : ψ ∈ range φ := hφ ▸ mem_insert_of_mem _ (mem_biUnion ht hψ)
    obtain ⟨n, rfl⟩ := hψD
    exact le_iSup (fun n => m (φ n)) n
  obtain ⟨F₀, hF₀, hFe⟩ := hZm.exists_eq_measurable_comp
  exact ⟨fun n => (φ n : ι), fun n => (φ n).2, F₀, hF₀, fun ω => congrFun hFe ω⟩

/-! ### The harmonic part is read off the middle field -/

section Markov

variable {N : Nest} {A : Launch}

/-- **The harmonic part is a function of the middle field.** Let `G` be a Markov projection of
the centered field onto an exterior open `W ⊆ ℍ`, and `χ` a cutoff vanishing on `ℍ` off `W` whose
`1 − χ` has compact support inside `ℍ ∩` (middle image). Then every value of the harmonic part
`h₀ − G h₀` is a.s. a Borel function of the middle field. -/
theorem markovCompl_local {q : ℝ} (hq : 0 < q) (hN : N.valid) (hA : A.valid N)
    {W : TopologicalSpace.Opens ℂ} (hW : (W : Set ℂ) ⊆ QuantumZipper.H)
    {G : HField → HField}
    (hd : InteractingSLE.GFF.IsMarkovDecomposition W hWin
      (fun T : HField => T - regular hWin (A.word.mean q))
      (fun T => G (T - regular hWin (A.word.mean q))) (gffLaw hWin (A.word.mean q)))
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχ01 : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hχc : HasCompactSupport (fun z => 1 - χ z)) (hχW : tsupport χ ∩ QuantumZipper.H ⊆ W)
    (hχO : tsupport (fun z => 1 - χ z) ∩ QuantumZipper.H ⊆ midK N A) (φ : HTest) :
    ∃ g : Fld N.middle.inside → ℝ, Measurable g ∧ ∀ᵐ x ∂paired q A.word,
      InteractingSLE.LocalSets.markovCompl G (x.2 - regular hWin (A.word.mean q)) φ =
        g (A.localField N q x.2) := by
  set m := A.word.mean q
  set R := regular hWin m
  have hh : LQGMetric.IsZeroBoundaryGFF hWin (fun T : HField => T - R) (gffLaw hWin m) :=
    N25_2.isZeroBoundaryGFF_gffLaw hWin_adm' (locInt_mean' q A.word)
  obtain ⟨Z, hZm, hZe⟩ := N4_1Germ.exists_measurable_markovCompl_germ' hh hW hd hχ hχ01 hχc
    hχW hχO φ
  obtain ⟨j, hj, F₀, hF₀, hZ⟩ := exists_seq_factor_iSup (fun (ψ : HTest) (T : HField) => (T - R) ψ)
    (S := {ψ : HTest | tsupport (ψ : ℂ → ℝ) ⊆ midK N A}) ⟨0, by simp⟩ (by exact hZm)
  choose gc hgcm hgc using fun n => capRead_id hN hA q (j n) (hj n)
  refine ⟨fun y => F₀ (fun n => gc n y - R (j n)), ?_, ?_⟩
  · exact hF₀.comp (measurable_pi_iff.2 fun n => (hgcm n).sub_const _)
  · have hmap : (paired q A.word).map Prod.snd = gffLaw hWin m := paired_snd' hq hA.1.1
    have hZe' : ∀ᵐ x ∂paired q A.word,
        InteractingSLE.LocalSets.markovCompl G (x.2 - R) φ = Z x.2 := by
      have h' : ∀ᵐ T ∂(paired q A.word).map Prod.snd,
          InteractingSLE.LocalSets.markovCompl G (T - R) φ = Z T := by
        rw [hmap]
        exact hZe
      exact MeasureTheory.ae_of_ae_map
        (measurable_snd (α := Curve) (β := HField)).aemeasurable h'
    filter_upwards [hZe', ae_all_iff.2 hgc] with x h1 h2
    have e2 : (fun n => (x.2 - R) (j n)) =
        fun n => gc n (A.localField N q x.2) - R (j n) := by
      funext n
      rw [sub_apply, h2 n]
      rfl
    rw [h1, hZ, e2]

/-- The exterior `ℍ ∖ K₀` of a compact set, as an open set. -/
def extW (K₀ : Set ℂ) (hK₀ : IsCompact K₀) : TopologicalSpace.Opens ℂ :=
  ⟨QuantumZipper.H \ K₀, QuantumZipper.isOpen_H.sdiff hK₀.isClosed⟩

end Markov

end IGBlueprint.Lib.N4_1
