import IGBlueprint.Lib.N43_5FinInH

/-!
# Node 43.5: a kernel from kernels on finitely many events

`Det P s d F`: on the event `s`, and off a null set, `F` is a function of `d`. `Piece`: a record `d` with a free field kernel which has the
same information on `s` as the record `F`. `green_glue`: pieces on a countable partition give a kernel for `F`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib

/-- On `s` the record `F` is a function of `d`, off a null set. -/
def Det (P : Measure HField) (s : Set HField) {D Y : Type} (d : HField → D) (F : HField → Y) : Prop :=
  ∃ Ω₀ : Set HField, (∀ᵐ h ∂P, h ∈ Ω₀) ∧ ∀ h ∈ Ω₀, ∀ h' ∈ Ω₀, h ∈ s → h' ∈ s → d h = d h' → F h = F h'

namespace Det

variable {P : Measure HField} {s : Set HField} {D Y Z : Type} {d : HField → D} {F : HField → Y} {G : HField → Z}

theorem trans (h : Det P s d F) (h' : Det P s F G) : Det P s d G := by
  obtain ⟨a, a1, a2⟩ := h
  obtain ⟨b, b1, b2⟩ := h'
  exact ⟨a ∩ b, by filter_upwards [a1, b1] with h x y using ⟨x, y⟩,
    fun h hh h' hh' hs hs' e => b2 h hh.2 h' hh'.2 hs hs' (a2 h hh.1 h' hh'.1 hs hs' e)⟩

theorem prod (h : Det P s d F) (h' : Det P s d G) : Det P s d fun x => (F x, G x) := by
  obtain ⟨a, a1, a2⟩ := h
  obtain ⟨b, b1, b2⟩ := h'
  exact ⟨a ∩ b, by filter_upwards [a1, b1] with h x y using ⟨x, y⟩,
    fun h hh h' hh' hs hs' e => Prod.ext (a2 h hh.1 h' hh'.1 hs hs' e) (b2 h hh.2 h' hh'.2 hs hs' e)⟩

theorem of_ae {Φ : D → Y} (h : ∀ᵐ x ∂P, x ∈ s → F x = Φ (d x)) : Det P s d F :=
  ⟨{x | x ∈ s → F x = Φ (d x)}, h, fun h a h' a' b b' e => by rw [a b, a' b', e]⟩

theorem mono {s' : Set HField} (h : Det P s d F) (hs : s' ⊆ s) : Det P s' d F := by
  obtain ⟨a, a1, a2⟩ := h
  exact ⟨a, a1, fun h hh h' hh' b b' => a2 h hh h' hh' (hs b) (hs b')⟩

theorem congr {s' : Set HField} {d' : HField → D} {F' : HField → Y} (h : Det P s d F) (hs : ∀ᵐ x ∂P, x ∈ s' → x ∈ s ∧ d x = d' x ∧ F x = F' x) :
    Det P s' d' F' := by
  obtain ⟨a, a1, a2⟩ := h
  refine ⟨a ∩ {x | x ∈ s' → x ∈ s ∧ d x = d' x ∧ F x = F' x}, by filter_upwards [a1, hs] with h x y using ⟨x, y⟩, ?_⟩
  rintro h ⟨b1, b2⟩ h' ⟨c1, c2⟩ hh hh' e
  obtain ⟨x1, x2, x3⟩ := b2 hh
  obtain ⟨y1, y2, y3⟩ := c2 hh'
  rw [← x3, ← y3]
  exact a2 h b1 h' c1 x1 y1 (by rw [x2, y2, e])

theorem refl : Det P s d d := ⟨univ, ae_of_all _ fun _ => mem_univ _, fun _ _ _ _ _ _ e => e⟩

/-- A determined record under a map of the field. -/
theorem pull {Q : Measure HField} {E : HField → HField} (hE : AEMeasurable E P) (hQ : P.map E = Q) (h : Det Q s d F) :
    Det P (E ⁻¹' s) (d ∘ E) (F ∘ E) := by
  obtain ⟨a, a1, a2⟩ := h
  rw [← hQ] at a1
  exact ⟨E ⁻¹' a, ae_of_ae_map hE a1, fun h hh h' hh' b b' e => a2 _ hh _ hh' b b' e⟩

end Det

variable {P : Measure HField} [IsProbabilityMeasure P] {D D' Y : Type} [MeasurableSpace D] [StandardBorelSpace D] [MeasurableSpace D']
  [StandardBorelSpace D'] [MeasurableSpace Y]

/-- An event which on `s` is a function of the record is known on `s`. -/
theorem known_det {d : HField → D} (hd : Measurable d) {s E : Set HField} (hs : NullMeasurableSet s P)
    (hS : ∃ S : Set D, ∀ᵐ h ∂P, h ∈ s ↔ d h ∈ S) (hE : NullMeasurableSet E P)
    (hD : Det P s d fun h => h ∈ E) : Known P (observed d) (s ∩ E) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : MeasurableSpace.CountablySeparated D := inferInstance
  obtain ⟨S, hS⟩ := hS
  obtain ⟨Ω₀, h1, h2⟩ := hD
  refine N42_1Fin.known_of_const (hs.inter hE) ?_
  filter_upwards [InteractingSLE.Exist.Staged.ae_ae_eq_of_comap (P := P) hd, CondKernelAe.ae_ae_condExpKernel (m := observed d) h1,
    CondKernelAe.ae_ae_condExpKernel (m := observed d) hS, h1, hS] with h₀ a1 a2 a3 a4 a5
  filter_upwards [a1, a2, a3] with h b1 b2 b3
  have e : h ∈ s ↔ h₀ ∈ s := by rw [b3, a5, b1]
  constructor
  · rintro ⟨c1, c2⟩
    exact ⟨e.1 c1, (iff_of_eq (h2 h b2 h₀ a4 c1 (e.1 c1) b1)).1 c2⟩
  · rintro ⟨c1, c2⟩
    exact ⟨e.2 c1, (iff_of_eq (h2 h b2 h₀ a4 (e.2 c1) c1 b1)).2 c2⟩

/-- The record `d` has a free field kernel, and on `s` the same information as `F`. The record `G` is a part of `F` with values in a standard
space. -/
structure Piece (P : Measure HField) (F : HField → Y) (G : HField → D') (s : Set HField) (d : HField → D) (A : HField → Set ℂ)
    (M : HField → HField) : Prop where
  md : Measurable d
  green : GreenGiven P (readSigma P d) id M A
  ms : NullMeasurableSet s P
  sd : ∃ S : Set D, ∀ᵐ h ∂P, h ∈ s ↔ d h ∈ S
  sG : ∃ S : Set D', ∀ᵐ h ∂P, h ∈ s ↔ G h ∈ S
  fwd : Det P s d F
  bwd : Det P s G d

namespace Piece

variable {F : HField → Y} {G : HField → D'} {s : Set HField} {d : HField → D} {A : HField → Set ℂ} {M : HField → HField}

theorem known_iff (p : Piece P F G s d A M) (hG : Measurable G) (hGF : readSigma P G ≤ readSigma P F) {s' : Set HField}
    (hs' : s' =ᵐ[P] s) (t : Set HField) :
    MeasurableSet[readSigma P d] (s' ∩ t) ↔ MeasurableSet[readSigma P F] (s' ∩ t) := by
  have hE : ∀ᵐ h ∂P, h ∈ s' ∩ t ↔ h ∈ s ∩ (s' ∩ t) := by
    filter_upwards [hs'] with h e
    have e : h ∈ s' ↔ h ∈ s := iff_of_eq e
    exact ⟨fun h1 => ⟨e.1 h1.1, h1⟩, fun h1 => h1.2⟩
  constructor
  · intro h
    obtain ⟨h1, _, ⟨C, hC, rfl⟩, h2⟩ := N42_1Fin.mem_readSigma.1 h
    refine hGF _ (N42_1Fin.mem_readSigma.2 ⟨h1, ?_⟩)
    obtain ⟨Ω₀, a1, a2⟩ := p.bwd
    obtain ⟨B, hB, h3⟩ := known_det hG p.ms p.sG h1.nullMeasurableSet (E := s' ∩ t)
      ⟨Ω₀ ∩ {h | h ∈ s' ∩ t ↔ d h ∈ C}, by filter_upwards [a1, h2] with h x y using ⟨x, y⟩, fun h b h' b' c c' e => by
        have e1 := a2 h b.1 h' b'.1 c c' e
        exact propext (b.2.trans (e1 ▸ b'.2.symm))⟩
    exact ⟨B, hB, by filter_upwards [hE, h3] with h x y using x.trans y⟩
  · intro h
    obtain ⟨h1, _, ⟨C, hC, rfl⟩, h2⟩ := N42_1Fin.mem_readSigma.1 h
    refine N42_1Fin.mem_readSigma.2 ⟨h1, ?_⟩
    obtain ⟨Ω₀, a1, a2⟩ := p.fwd
    obtain ⟨B, hB, h3⟩ := known_det p.md p.ms p.sd h1.nullMeasurableSet (E := s' ∩ t)
      ⟨Ω₀ ∩ {h | h ∈ s' ∩ t ↔ F h ∈ C}, by filter_upwards [a1, h2] with h x y using ⟨x, y⟩, fun h b h' b' c c' e => by
        have e1 := a2 h b.1 h' b'.1 c c' e
        exact propext (b.2.trans (e1 ▸ b'.2.symm))⟩
    exact ⟨B, hB, by filter_upwards [hE, h3] with h x y using x.trans y⟩

omit [MeasurableSpace D'] [StandardBorelSpace D'] [MeasurableSpace Y] in
/-- A measurable version of the event. -/
theorem exists_meas (p : Piece P F G s d A M) : ∃ s', s' =ᵐ[P] s ∧ MeasurableSet s' ∧ MeasurableSet[readSigma P d] s' := by
  obtain ⟨s', -, h1, h2⟩ := p.ms.exists_measurable_superset_ae_eq
  refine ⟨s', h2, h1, N42_1Fin.mem_readSigma.2 ⟨h1, ?_⟩⟩
  obtain ⟨B, hB, h3⟩ := known_det p.md p.ms p.sd (MeasurableSet.univ (α := HField)).nullMeasurableSet
    ⟨univ, ae_of_all _ fun _ => mem_univ _, fun h _ h' _ _ _ _ => by simp⟩
  refine ⟨B, hB, ?_⟩
  filter_upwards [h2, h3] with h x y
  have x : h ∈ s' ↔ h ∈ s := iff_of_eq x
  rw [x, ← y]; simp

theorem known (p : Piece P F G s d A M) (hG : Measurable G) (hGF : readSigma P G ≤ readSigma P F) {B : Set HField}
    (hB : MeasurableSet B) : Known P (readSigma P F) (s ∩ M ⁻¹' B) := by
  obtain ⟨s', h1, h2, h3⟩ := p.exists_meas
  obtain ⟨C, hC, h4⟩ := p.green.2.1 B hB
  refine ⟨s' ∩ C, (p.known_iff hG hGF h1 C).1 (h3.inter hC), ?_⟩
  filter_upwards [h1, h4] with h x y
  have x : h ∈ s' ↔ h ∈ s := iff_of_eq x
  show _ ∧ _ ↔ _ ∧ _
  rw [x, ← y]

theorem char (p : Piece P F G s d A M) (hG : Measurable G) (hGF : readSigma P G ≤ readSigma P F) (φ : HTest) :
    ∀ᵐ h ∂P, h ∈ s → P[fun h : HField => cis (h φ) | readSigma P F] h = charGaussian (M h φ) (greenCov (A h) φ φ) := by
  obtain ⟨s', h1, h2, h3⟩ := p.exists_meas
  have h4 := condExp_ae_eq_restrict_of_measurableSpace_eq_on (μ := P) (f := fun h : HField => cis (h φ)) (N42_1Fin.readSigma_le d) (N42_1Fin.readSigma_le F) h3
    (p.known_iff hG hGF h1)
  filter_upwards [(ae_restrict_iff' h2).1 h4, p.green.2.2 φ, h1] with h a b c hh
  have c : h ∈ s' ↔ h ∈ s := iff_of_eq c
  rw [← a (c.2 hh)]; exact b

end Piece

/-- **A kernel from pieces.** -/
theorem green_glue {ι : Type} [Countable ι] {F : HField → Y} {G : HField → D'} (hG : Measurable G) (hGF : readSigma P G ≤ readSigma P F)
    (I : HField → ι) {d : ι → HField → D} {A : ι → HField → Set ℂ} {M : ι → HField → HField}
    (p : ∀ i, Piece P F G {h | I h = i} (d i) (A i) (M i)) :
    GreenGiven P (readSigma P F) id (fun h => M (I h) h) (fun h => A (I h) h) := by
  refine ⟨?_, fun B hB => ?_, fun φ => ?_⟩
  · have h1 : ⋃ i, {h | I h = i} = univ := by ext h; simp
    rw [← Measure.restrict_univ (μ := P), ← h1, aemeasurable_iUnion_iff]
    intro i
    refine ((p i).green.1.mono_measure Measure.restrict_le_self).congr ?_
    refine (ae_restrict_iff'₀ (p i).ms).2 (ae_of_all _ fun h hh => ?_)
    have hh : I h = i := hh
    show M i h = M (I h) h
    rw [hh]
  · choose C hC h1 using fun i => (p i).known hG hGF hB
    refine ⟨⋃ i, C i, MeasurableSet.iUnion hC, ?_⟩
    filter_upwards [ae_all_iff.2 h1] with h a
    rw [mem_iUnion]
    constructor
    · intro h2; exact ⟨I h, (a (I h)).1 ⟨rfl, h2⟩⟩
    · rintro ⟨i, hi⟩
      obtain ⟨h3, h4⟩ := (a i).2 hi
      have h3 : I h = i := h3
      subst h3; exact h4
  · filter_upwards [ae_all_iff.2 fun i => (p i).char hG hGF φ] with h a
    exact a (I h) rfl

end IGBlueprint.Lib.N43_5Fin
