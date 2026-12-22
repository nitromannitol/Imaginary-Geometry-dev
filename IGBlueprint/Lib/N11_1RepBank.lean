import IGBlueprint.Lib.N11_1RepDefs
import IGBlueprint.Lib.N11_1FinAsmB
import IGBlueprint.Lib.N19_2
import IGBlueprint.Lib.DefectA06Cut
import IGBlueprint.Lib.N7_1Field

/-! # Node 11.1 with bank means: two easy bank matches -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_1Rep

open IGBlueprint
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinCur (cutE)

variable {n N : ℕ} {k δ B : ℝ} {P Q : Partition n} {Z : Region}

theorem core_half (h : P.valid N B δ) : MapsTo P.core half half := fun _ hz => by
  obtain ⟨z, -, e⟩ := h.2.2.2.2.2.1
  have h1 : P.core '' half ⊆ half := by
    show P.common ⊆ half
    rw [e]
    exact (connectedComponentIn_subset _ _).trans diff_subset
  exact h1 (mem_image_of_mem P.core hz)

theorem core_cont (h : P.valid N B δ) : ContinuousOn P.core (closure half) := h.2.2.2.2.1.1.1.2

theorem core_closure (h : P.valid N B δ) : MapsTo P.core (closure half) (closure half) :=
  (core_half h).closure_of_continuousOn (core_cont h)

theorem core_zero (h : P.valid N B δ) : P.core (pt 0) = pt 0 := h.2.2.2.2.1.1.2.1

theorem f_cont (h : P.valid N B δ) : ContinuousOn P.d.f (closure half) := h.1.2.1.2

theorem trace_core (h : P.valid N B δ) {e : Curve} (he : e.trace ⊆ closure half) :
    (e.map P.core).trace = P.core '' e.trace := N19_2.trace_map_eq he (core_cont h)

theorem trace_phys (h : P.valid N B δ) {e : Curve} (he : e.trace ⊆ closure half) :
    (P.physical e).trace = P.d.f '' (e.map P.core).trace := by
  have h1 : ContinuousOn (P.d.f ∘ P.core) (closure half) :=
    (f_cont h).comp (core_cont h) (core_closure h)
  rw [trace_core h he, ← image_comp]
  exact N19_2.trace_map_eq he h1

theorem wn_H (P : Partition n) (Z : Region) : wn P Z ⊆ H := inter_subset_left

theorem f_nc (h : P.valid N B δ) {y : Sph} (hy : y ∈ P.d.region) :
    InverseOn P.d.f half y ∈ half ∧ P.d.f (InverseOn P.d.f half y) = y :=
  Classical.epsilon_spec (p := fun x => x ∈ half ∧ P.d.f x = y) hy

/-- The change of coordinates in the window. -/
theorem tr_spec (hQ : Q.valid N B δ) {z : ℂ} (hz : P.d.f (pt z) ∈ Q.d.region) :
    tr P Q z ∈ H ∧ Q.d.f (pt (tr P Q z)) = P.d.f (pt z) := by
  obtain ⟨h1, h2⟩ := f_nc hQ hz
  obtain ⟨w, hw, e⟩ := h1
  have h3 : tr P Q z = w := by
    show value (InverseOn Q.d.f half (P.d.f (pt z))) = w
    rw [← e]; rfl
  rw [h3, e]
  exact ⟨hw, h2⟩

theorem inj_f (hQ : Q.valid N B δ) {z w : ℂ} (hz : z ∈ H) (hw : w ∈ H)
    (h : Q.d.f (pt z) = Q.d.f (pt w)) : z = w :=
  pt_inj (hQ.1.2.1.1.2.2.1.injOn (mem_image_of_mem _ hz) (mem_image_of_mem _ hw) h)

theorem tr_bij (hP : P.valid N B δ) (hQ : Q.valid N B δ) (h : P.d.region ∩ Z = Q.d.region ∩ Z) :
    BijOn (tr P Q) (wn P Z) (wn Q Z) := by
  have h1 : ∀ z ∈ wn P Z, P.d.f (pt z) ∈ Q.d.region := fun z hz =>
    (h.subset ⟨mem_image_of_mem _ (mem_image_of_mem _ hz.1), interior_subset hz.2⟩).1
  refine ⟨fun z hz => ?_, fun z hz w hw e => ?_, fun w hw => ?_⟩
  · obtain ⟨a, b⟩ := tr_spec hQ (h1 z hz)
    exact ⟨a, mem_preimage.2 (by rw [Function.comp_apply, b]; exact hz.2)⟩
  · have a := (tr_spec hQ (h1 z hz)).2
    have b := (tr_spec hQ (h1 w hw)).2
    rw [e] at a
    exact inj_f hP hz.1 hw.1 (a.symm.trans b)
  · have a : Q.d.f (pt w) ∈ P.d.region :=
      (h.symm.subset ⟨mem_image_of_mem _ (mem_image_of_mem _ hw.1), interior_subset hw.2⟩).1
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := a
    have hz' : z ∈ wn P Z := ⟨hz, mem_preimage.2 (by rw [Function.comp_apply, e]; exact hw.2)⟩
    refine ⟨z, hz', inj_f hQ (tr_spec hQ (h1 z hz')).1 hw.1 ?_⟩
    rw [(tr_spec hQ (h1 z hz')).2, e]

theorem trace_zero (h : P.valid N B δ) : ((Curve.const (pt 0)).map P.core).trace = {pt 0} := by
  have h1 : (Curve.const (pt 0)).trace = {pt 0} := DefectA06.trace_const _
  have h2 : pt 0 ∈ closure half := by
    have : (0 : ℂ) ∈ closure H := by
      have : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
      rw [this]; simp
    exact image_closure_subset_closure_image pt_open.continuous (mem_image_of_mem _ this)
  rw [trace_core h (by rw [h1]; exact singleton_subset_iff.2 h2), h1, image_singleton, core_zero h]

theorem off_zero (h : P.valid N B δ) (A : Set ℂ) (hA : A ⊆ H) :
    A \ pt ⁻¹' ((Curve.const (pt 0)).map P.core).trace = A := by
  rw [trace_zero h]
  refine sdiff_eq_left.2 (disjoint_left.2 fun z hz h0 => ?_)
  have : z = 0 := pt_inj h0
  have h1 : (0 : ℝ) < z.im := hA hz
  rw [this] at h1
  exact lt_irrefl _ h1

/-- The initial means match. -/
theorem _root_.IGBlueprint.Comparison.bankMatch.zero (hP : P.valid N B δ) (hQ : Q.valid N B δ)
    (h : P.d.region ∩ Z = Q.d.region ∩ Z) {c e : Curve} {m m' : ℂ → ℝ}
    (hb : bankMatch k Z P Q c e m m') :
    Bank k Z P Q (Curve.const (pt 0)) (Curve.const (pt 0)) (P.d.w.mean k) (Q.d.w.mean k) := by
  obtain ⟨-, a, h2, h3, -⟩ := hb
  unfold Bank
  rw [off_zero hP _ (wn_H P Z), off_zero hQ _ (wn_H Q Z)]
  exact ⟨tr_bij hP hQ h, a, h2, h3⟩

theorem closure_pt {V : Set ℂ} (hV : V ⊆ H) {u : Sph} (hu : u ∈ closure (pt '' V)) (hu' : u ∉ pt '' H) :
    u = pole ∨ ∃ x : ℝ, u = pt x := by
  rcases eq_or_ne u pole with h | h
  · exact Or.inl h
  refine Or.inr ?_
  obtain ⟨z, rfl⟩ : ∃ z, pt z = u := ⟨value u, pt_value h⟩
  have h1 : z ∈ closure V := by
    have := pt_open.isInducing.closure_eq_preimage_closure_image V
    rw [this]; exact hu
  have h2 : 0 ≤ z.im := by
    have : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
    have h3 := closure_mono hV h1
    rw [this] at h3; exact h3
  have h3 : z.im = 0 := le_antisymm (not_lt.1 fun h => hu' (mem_image_of_mem _ h)) h2
  exact ⟨z.re, congrArg pt (Complex.ext rfl h3)⟩

/-- **A record which does not come near the gates matches the start.** -/
theorem bank_quiet (h : P.valid N B δ) {e : Curve} (he : e.trace ⊆ closure half) {a : Stage} {T : ℝ≥0∞}
    (hc : e.map P.core = cutE a T) {m : ℂ → ℝ} (hm : Mean k P.d.w a T m)
    (hd : Disjoint (P.physical e).trace Z) :
    Bank k Z P P e (Curve.const (pt 0)) m (P.d.w.mean k) := by
  have hd' : ∀ u ∈ (e.map P.core).trace, P.d.f u ∉ Z := fun u hu hz =>
    disjoint_left.1 hd (by rw [trace_phys h he]; exact mem_image_of_mem _ hu) hz
  have hV : wn P Z \ pt ⁻¹' (e.map P.core).trace = wn P Z :=
    sdiff_eq_left.2 (disjoint_left.2 fun z hz h0 => hd' _ h0 (interior_subset hz.2))
  have hoff : wn P Z ⊆ off (cutE a T) := fun z hz =>
    ⟨hz.1, fun h0 => hd' _ (hc ▸ h0) (interior_subset hz.2)⟩
  have htr : EqOn (tr P P) id H := fun z hz => by
    obtain ⟨a, b⟩ := tr_spec (P := P) h (mem_image_of_mem P.d.f (mem_image_of_mem pt hz))
    exact inj_f h a hz b
  have hop : IsOpen (wn P Z) := by
    have h1 : ContinuousOn (P.d.f ∘ pt) H :=
      ((f_cont h).mono subset_closure).comp pt_open.continuous.continuousOn (mapsTo_image _ _)
    exact h1.isOpen_inter_preimage QuantumZipper.isOpen_H isOpen_interior
  unfold Bank
  rw [off_zero h _ (wn_H P Z), hV]
  refine ⟨tr_bij h h rfl, fun _ => 0, ⟨continuousOn_const, fun z hz => ?_⟩, ?_⟩
  · have h1 : deriv (tr P P) z = 1 := by
      have : tr P P =ᶠ[𝓝 z] id := by
        filter_upwards [hop.mem_nhds hz] with w hw using htr hw.1
      rw [this.deriv_eq, deriv_id]
    rw [h1]
    exact ⟨one_ne_zero, by simp [cis]⟩
  have hw : ∀ z ∈ wn P Z, m z - P.d.w.mean k (tr P P z) + chi k * 0 = m z - P.d.w.mean k z := fun z hz => by
    rw [htr hz.1]; simp
  refine ⟨fun z hz => ?_, fun u hu hZ => ?_⟩
  · have h1 : InnerProductSpace.HarmonicAt (fun z => m z - P.d.w.mean k z) z :=
      (hm.harm z (hoff hz)).sub ((N7_1F.mean_spec k P.d.w).1 z hz.1)
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 h1
    filter_upwards [hop.mem_nhds hz] with w hw' using hw w hw'
  · have hle : comap pt (𝓝 u) ⊓ 𝓟 (wn P Z) ≤ 𝓟 (wn P Z) := inf_le_right
    have hue : u ∉ (e.map P.core).trace := fun h0 => hd' _ h0 (interior_subset hZ)
    rw [hc] at hue
    have key : Tendsto (fun z => m z - P.d.w.mean k z) (comap pt (𝓝 u) ⊓ 𝓟 (wn P Z)) (𝓝 0) := by
      have hu' : u ∉ pt '' H := fun ⟨z, hz, e⟩ => hu.2 ⟨z, ⟨hz, mem_preimage.2 (by rw [Function.comp_apply, e]; exact hZ)⟩, e⟩
      rcases closure_pt (wn_H P Z) hu.1 hu' with rfl | ⟨x, rfl⟩
      · refine (hm.far hue).mono_left (inf_le_inf (le_of_eq ?_) (principal_mono.2 hoff))
        rw [← coclosedCompact_eq_cocompact]
        exact OnePoint.comap_coe_nhds_infty
      · refine (hm.calm x hue).mono_left (inf_le_inf (le_of_eq ?_) (principal_mono.2 hoff))
        exact (pt_open.isInducing.nhds_eq_comap _).symm
    exact key.congr' (hle (by exact fun z hz => (hw z hz).symm))

end IGBlueprint.Lib.N11_1Rep
