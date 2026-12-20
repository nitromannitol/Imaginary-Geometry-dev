import IGBlueprint.Lib.N15_1Same
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N4_5E
import IGBlueprint.Lib.HydroBdry
import InteractingSLE.Spec.Supplement.PocketShapeDetJordan
import InteractingSLE.Foundations.PrimeEnd.Jordan

/-!
# Node 15.1 (C): the gap chambers

* `T`, `run_T`, `time_cases`, `image_run_*`, `trace_between*`, `openTrace_between*`: the parts of the
  chord of a proper curve between two of its points are the images of parameter intervals.
* `chamber_eq_of`: a gap chamber is determined by its region once the only common points of the two
  curves on its frontier are the two ends of a given chamber.
* `Ψ`: `ζ ↦ -1/ζ - i` on the sphere, the inverse of Leo's `GB11Chart.mu`.
* `bounded_pocket`, `unbounded_pocket`: a shaped pocket's frontier on the sphere is its two wall arcs
  (and `pole`), and it has a strip chart from its entry to its exit: Leo's Jordan boundary of the
  shape (`PocketShapeDet`) with `N4_5.exists_stripChart`, moved by `Ψ` in the unbounded case.
* `chord_gap_of`, `chord_gaps`, `chord_linear`: the clauses `gaps` and `linear` of `FrontierCore`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_1

open IGBlueprint

/-! ### Parts of a chord -/

theorem openTrace_part' {c : Curve} (hc : c.Simple) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    (c.part u v).openTrace = c.run '' Ioo u v := by
  rw [N4_5B.openTrace_part hc hu huv hv]
  have hvu : 0 < v - u := by linarith
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨u + (v - u) * s, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(y - u) / (v - u), ⟨div_pos (by linarith [hy.1]) hvu, (div_lt_one hvu).2 (by linarith [hy.2])⟩, ?_⟩
    congr 1
    field_simp
    ring

theorem tau_surj {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) : ∃ r : ℝ≥0, (tauI r : ℝ) = w := by
  have h1 : 0 < 1 - w := by linarith
  refine ⟨(w / (1 - w)).toNNReal, ?_⟩
  show ((w / (1 - w)).toNNReal : ℝ) / (1 + ((w / (1 - w)).toNNReal : ℝ)) = w
  rw [Real.coe_toNNReal _ (div_nonneg hw0 h1.le)]
  field_simp
  ring

variable {γ : ℝ≥0 → ℂ} (hγ : InteractingSLE.Supp9B.IsProperCurve γ)

/-- The time of the chord at the parameter `t`. -/
def T (t : ℝ≥0) : ℝ := (N4_3Rep.Phi (chordRaw hγ) (tauI t) : ℝ)

theorem T_strictMono : StrictMono (T hγ) := fun _ _ h =>
  Subtype.coe_lt_coe.2 (phi_strictMono hγ (tau_strictMono h))

theorem T_nonneg (t : ℝ≥0) : 0 ≤ T hγ t := (N4_3Rep.Phi (chordRaw hγ) (tauI t)).2.1

theorem T_lt_one (t : ℝ≥0) : T hγ t < 1 := by
  have h := phi_strictMono hγ (show tauI t < 1 from tau_lt_one t)
  rw [phi_one] at h
  exact h

theorem run_T (t : ℝ≥0) : (chordOf hγ).run (T hγ t) = pt (γ t) :=
  (chord_run_phi hγ _).trans (chordRaw_tau hγ t)

theorem run_one' : (chordOf hγ).run 1 = pole := by
  have h := (chord_run_phi hγ 1).trans (chordRaw_one hγ)
  rwa [phi_one] at h

theorem ft_T (t : ℝ≥0) : (chordOf hγ).firstTime {pt (γ t)} = T hγ t := chord_ft_pt hγ t

theorem time_cases {y : ℝ} (hy : y ∈ unitInterval) : y = 1 ∨ ∃ r, y = T hγ r := by
  obtain ⟨w, hw⟩ := N4_3Rep.Phi_surj (chordRaw hγ) (N4_5B.clock_pos (chordRaw_inj hγ)) ⟨y, hy⟩
  have hy' : y = (N4_3Rep.Phi (chordRaw hγ) w : ℝ) := by rw [hw]
  rcases w.2.2.lt_or_eq with h | h
  · obtain ⟨r, hr⟩ := tau_surj w.2.1 h
    have : tauI r = w := Subtype.ext hr
    exact Or.inr ⟨r, by rw [hy', T, this]⟩
  · left
    have : w = 1 := Subtype.ext h
    rw [hy', this, phi_one]; rfl

theorem image_run_Icc (a b : ℝ≥0) :
    (chordOf hγ).run '' Icc (T hγ a) (T hγ b) = pt '' (γ '' Icc a b) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases time_cases hγ ⟨(T_nonneg hγ a).trans hy.1, hy.2.trans (T_lt_one hγ b).le⟩ with h | ⟨r, rfl⟩
    · exact absurd (h ▸ hy.2) (not_le.2 (T_lt_one hγ b))
    · exact ⟨γ r, ⟨r, ⟨(T_strictMono hγ).le_iff_le.1 hy.1, (T_strictMono hγ).le_iff_le.1 hy.2⟩, rfl⟩,
        (run_T hγ r).symm⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨T hγ r, ⟨(T_strictMono hγ).monotone hr.1, (T_strictMono hγ).monotone hr.2⟩, run_T hγ r⟩

theorem image_run_Ioo (a b : ℝ≥0) :
    (chordOf hγ).run '' Ioo (T hγ a) (T hγ b) = pt '' (γ '' Ioo a b) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases time_cases hγ ⟨(T_nonneg hγ a).trans hy.1.le, hy.2.le.trans (T_lt_one hγ b).le⟩ with
      h | ⟨r, rfl⟩
    · exact absurd (h ▸ hy.2) (not_lt.2 (T_lt_one hγ b).le)
    · exact ⟨γ r, ⟨r, ⟨(T_strictMono hγ).lt_iff_lt.1 hy.1, (T_strictMono hγ).lt_iff_lt.1 hy.2⟩, rfl⟩,
        (run_T hγ r).symm⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨T hγ r, ⟨T_strictMono hγ hr.1, T_strictMono hγ hr.2⟩, run_T hγ r⟩

theorem image_run_Icc_one (a : ℝ≥0) :
    (chordOf hγ).run '' Icc (T hγ a) 1 = pt '' (γ '' Ici a) ∪ {pole} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases time_cases hγ ⟨(T_nonneg hγ a).trans hy.1, hy.2⟩ with rfl | ⟨r, rfl⟩
    · exact Or.inr (run_one' hγ)
    · exact Or.inl ⟨γ r, ⟨r, (T_strictMono hγ).le_iff_le.1 hy.1, rfl⟩, (run_T hγ r).symm⟩
  · rintro (⟨_, ⟨r, hr, rfl⟩, rfl⟩ | rfl)
    · exact ⟨T hγ r, ⟨(T_strictMono hγ).monotone hr, (T_lt_one hγ r).le⟩, run_T hγ r⟩
    · exact ⟨1, ⟨(T_lt_one hγ a).le, le_rfl⟩, run_one' hγ⟩

theorem image_run_Ioo_one (a : ℝ≥0) :
    (chordOf hγ).run '' Ioo (T hγ a) 1 = pt '' (γ '' Ioi a) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases time_cases hγ ⟨(T_nonneg hγ a).trans hy.1.le, hy.2.le⟩ with rfl | ⟨r, rfl⟩
    · exact absurd hy.2 (lt_irrefl _)
    · exact ⟨γ r, ⟨r, (T_strictMono hγ).lt_iff_lt.1 hy.1, rfl⟩, (run_T hγ r).symm⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨T hγ r, ⟨T_strictMono hγ hr, T_lt_one hγ r⟩, run_T hγ r⟩

theorem trace_between {a b : ℝ≥0} (hab : a ≤ b) :
    ((chordOf hγ).between (pt (γ a)) (pt (γ b))).trace = pt '' (γ '' Icc a b) := by
  unfold Curve.between
  rw [ft_T, ft_T, trace_part _ (T_nonneg hγ a) ((T_strictMono hγ).monotone hab) (T_lt_one hγ b).le,
    image_run_Icc]

theorem trace_between_pole (a : ℝ≥0) :
    ((chordOf hγ).between (pt (γ a)) pole).trace = pt '' (γ '' Ici a) ∪ {pole} := by
  unfold Curve.between
  rw [ft_T, chord_ft_pole, trace_part _ (T_nonneg hγ a) (T_lt_one hγ a).le le_rfl, image_run_Icc_one]

theorem openTrace_between {a b : ℝ≥0} (hab : a < b) :
    ((chordOf hγ).between (pt (γ a)) (pt (γ b))).openTrace = pt '' (γ '' Ioo a b) := by
  unfold Curve.between
  rw [ft_T, ft_T, openTrace_part' (chordOf_simple hγ) (T_nonneg hγ a) (T_strictMono hγ hab)
    (T_lt_one hγ b).le, image_run_Ioo]

theorem openTrace_between_pole (a : ℝ≥0) :
    ((chordOf hγ).between (pt (γ a)) pole).openTrace = pt '' (γ '' Ioi a) := by
  unfold Curve.between
  rw [ft_T, chord_ft_pole, openTrace_part' (chordOf_simple hγ) (T_nonneg hγ a) (T_lt_one hγ a) le_rfl,
    image_run_Ioo_one]

theorem chord_run_ft {x : Sph} (hx : x ∈ (chordOf hγ).trace) :
    (chordOf hγ).run ((chordOf hγ).firstTime {x}) = x ∧
      (chordOf hγ).firstTime {x} ∈ unitInterval := by
  rcases chord_cases hγ hx with rfl | ⟨t, rfl⟩
  · rw [chord_ft_pole]; exact ⟨run_one' hγ, ⟨zero_le_one, le_rfl⟩⟩
  · rw [ft_T]; exact ⟨run_T hγ t, ⟨T_nonneg hγ t, (T_lt_one hγ t).le⟩⟩

omit hγ in
/-- **A gap chamber is determined by its region**, once the only common points of the two curves
on the frontier are the two ends of the given chamber. -/
theorem chamber_eq_of {L R : Curve} {C C' : Chamber}
    (hrunL : ∀ x ∈ L.trace, L.run (L.firstTime {x}) = x ∧ L.firstTime {x} ∈ unitInterval)
    (hrunR : ∀ x ∈ R.trace, R.run (R.firstTime {x}) = x ∧ R.firstTime {x} ∈ unitInterval)
    (hC' : C'.gap L R) (hU : C'.U = C.U) (hne : C.leave ≠ C.enter) (hCp : L.precedes C.leave C.enter)
    (hmem : C.leave ∈ frontier C.U ∧ C.enter ∈ frontier C.U)
    (hcont : ∀ x ∈ frontier C.U, x ∈ L.trace → x ∈ R.trace → x = C.leave ∨ x = C.enter) :
    C' = C := by
  obtain ⟨-, -, hpL, hpR, hfr, -⟩ := hC'
  rw [hU] at hfr
  set a := L.firstTime {C'.leave}
  set b := L.firstTime {C'.enter}
  set a' := R.firstTime {C'.leave}
  set b' := R.firstTime {C'.enter}
  have hlL := hrunL _ hpL.1
  have heL := hrunL _ hpL.2.1
  have hlR := hrunR _ hpR.1
  have heR := hrunR _ hpR.2.1
  have htrL : (L.between C'.leave C'.enter).trace = L.run '' Icc a b :=
    trace_part L hlL.2.1 hpL.2.2 heL.2.2
  have htrR : (R.between C'.leave C'.enter).trace = R.run '' Icc a' b' :=
    trace_part R hlR.2.1 hpR.2.2 heR.2.2
  have hl' : C'.leave ∈ frontier C.U := by
    rw [hfr, htrL]; exact Or.inl ⟨a, ⟨le_rfl, hpL.2.2⟩, hlL.1⟩
  have he' : C'.enter ∈ frontier C.U := by
    rw [hfr, htrL]; exact Or.inl ⟨b, ⟨hpL.2.2, le_rfl⟩, heL.1⟩
  have hne' : C'.leave ≠ C'.enter := by
    intro h
    have hab : a = b := by simp only [a, b, h]
    have hab' : a' = b' := by simp only [a', b', h]
    have hsub : frontier C.U ⊆ {C'.leave} := by
      rw [hfr, htrL, htrR, hab, hab', Icc_self, Icc_self, image_singleton, image_singleton]
      rintro x (rfl | rfl)
      · rw [← hab]; exact hlL.1
      · rw [← hab']; exact hlR.1
    exact hne ((hsub hmem.1).trans (hsub hmem.2).symm)
  have hfteq : ∀ {x y : Sph}, x ∈ L.trace → y ∈ L.trace → L.firstTime {x} = L.firstTime {y} → x = y :=
    fun hx hy h => by rw [← (hrunL _ hx).1, h, (hrunL _ hy).1]
  rcases hcont _ hl' hpL.1 hpR.1 with h1 | h1 <;> rcases hcont _ he' hpL.2.1 hpR.2.1 with h2 | h2
  · exact absurd (h1.trans h2.symm) hne'
  · obtain ⟨U, e, l⟩ := C'
    obtain ⟨U₀, e₀, l₀⟩ := C
    simp only at hU h1 h2
    rw [hU, h1, h2]
  · exfalso
    rw [h1, h2] at hpL
    exact hne (hfteq hCp.1 hCp.2.1 (le_antisymm hCp.2.2 hpL.2.2))
  · exact absurd (h1.trans h2.symm) hne'

/-! ### The sphere map inverting Leo's `mu` -/

section Pocket

open InteractingSLE InteractingSLE.Theorem14

/-- `ζ ↦ -1/ζ - i` on the sphere (`0 ↦ pole`): the inverse of Leo's `GB11Chart.mu`. -/
def Ψ : Sph ≃ₜ Sph := (Homeomorph.neg ℂ).onePointCongr.trans N4_5E.Θ

theorem Ψ_pt {ζ : ℂ} (hζ : ζ ≠ 0) : Ψ (pt ζ) = pt (GB11Chart.muInv ζ) := by
  show N4_5E.Θ (pt (-ζ)) = _
  rw [N4_5E.Θ_pt (neg_ne_zero.2 hζ), GB11Chart.muInv, inv_neg]

theorem Ψ_zero : Ψ (pt 0) = pole := by
  show N4_5E.Θ (pt (-0)) = pole
  rw [neg_zero]
  exact N4_5E.Θ_zero

theorem Ψ_mu {z : ℂ} (hz : z ∈ QuantumZipper.Hbar) : Ψ (pt (GB11Chart.mu z)) = pt z := by
  rw [Ψ_pt (GB11Chart.mu_ne_zero_of_mem_Hbar hz), GB11Chart.muInv_mu]

theorem Ψ_diff : ∀ w : ℂ, Ψ (pt w) ≠ pole → DifferentiableAt ℂ (value ∘ Ψ ∘ pt) w := by
  intro w hw
  have hw0 : w ≠ 0 := fun h => hw (h ▸ Ψ_zero)
  refine (((differentiableAt_inv hw0).neg).sub_const Complex.I).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hw0] with w' hw'
  show value (Ψ (pt w')) = -w'⁻¹ - Complex.I
  rw [Ψ_pt hw']; rfl

theorem image_Ψ {V : Set ℂ} (hV : V ⊆ QuantumZipper.Hbar) :
    Ψ '' (pt '' (GB11Chart.mu '' V)) = pt '' V := by
  rw [image_image, image_image]
  exact image_congr fun z hz => Ψ_mu (hV hz)

/-! ### Bounded and unbounded pockets -/

variable {γL γR : ℝ≥0 → ℂ} (hL : Supp9B.IsProperCurve γL) (hR : Supp9B.IsProperCurve γR)
  (hL0 : γL 0 = 0) (hR0 : γR 0 = 0)
  (hco : ∀ s s' t t' : ℝ≥0, γR s = γL t → γR s' = γL t' → (s < s' ↔ t < t'))

include hR hR0 in
theorem flowR : GB11.IsCompleteSimpleFlow γR := ⟨hR.1, hR.2.1, hR0, fun t => hR.2.2.1 t, hR.2.2.2⟩

theorem range_sub_Hbar (hγ : Supp9B.IsProperCurve γR) : range γR ⊆ QuantumZipper.Hbar := by
  rintro _ ⟨r, rfl⟩; exact hγ.2.2.1 r

theorem pocket_sub_Hbar {V : Set ℂ} (hV : V ∈ betweenComponents (range γR) (range γL)) :
    V ⊆ QuantumZipper.Hbar := fun z hz =>
  GB11Chart.mem_Hbar_of_mem_H (Sec7.Prop74B.subset_of_mem_betweenComponents hV hz).1

include hL hR hL0 hR0 in
theorem pocket_open {V : Set ℂ} (hV : V ∈ betweenComponents (range γR) (range γL)) : IsOpen V :=
  GW4Reg.isOpen_of_mem_betweenComponents (GW3SidedProof.isClosed_range_of_isProperCurve hR hR0)
    (GW3SidedProof.isClosed_range_of_isProperCurve hL hL0) hV

theorem pocket_connected {V : Set ℂ} (hV : V ∈ betweenComponents (range γR) (range γL)) :
    IsConnected V := by
  obtain ⟨z, hz, -, -, rfl⟩ := hV
  exact isConnected_connectedComponentIn_iff.2 hz

open LQGMetric.JordanMap in
include hL hR hL0 hR0 hco in
/-- **A bounded pocket**: its frontier on the sphere is the two wall arcs, and it has a strip chart
from its entry to its exit. -/
theorem bounded_pocket {V : Set ℂ} (hV : V ∈ betweenComponents (range γR) (range γL))
    {s t : ℝ≥0} {u v : ℝ≥0∞} (hs : GW4Reg.IsPocketShape γR γL V s t u v) (hu : u ≠ ⊤) :
    frontier (pt '' V) = pt '' (γR '' Icc s u.toNNReal) ∪ pt '' (γL '' Icc t v.toNNReal) ∧
    ∃ f, StripChart f (pt '' V) (pt (γR u.toNNReal)) (pt (γR s)) := by
  have hfR := flowR hR hR0
  have hfL := flowR hL hL0
  have hVo := pocket_open hL hR hL0 hR0 hV
  have hVc := pocket_connected hV
  have hVb : Bornology.IsBounded V := (hs.entry hu).2.2
  have hfr := PocketShapeDet.frontier_eq_of_bounded_shape hfR hfL hco hV hs hu
  have hJ : IsJordanCurve (frontier V) := by
    rw [hfr]; exact PocketShapeDet.isJordanCurve_of_bounded_shape hfR hfL hco hV hs hu
  refine ⟨by rw [HydroBdry.frontier_pt_image hVo hVb, hfr, image_union], ?_⟩
  obtain ⟨z₀, hz₀⟩ := hVc.nonempty
  have hDeq := InteractingSLE.connectedComponentIn_compl_frontier_eq hVo hVc hz₀
  have hz₀Γ : z₀ ∈ (frontier V)ᶜ := fun h => (hVo.frontier_eq ▸ h).2 hz₀
  have hsu : s < u.toNNReal := by
    have := hs.lt
    rw [← ENNReal.coe_toNNReal hu] at this
    exact ENNReal.coe_lt_coe.1 this
  have hx : γR u.toNNReal ∈ frontier V := by rw [hfr]; exact Or.inl ⟨_, ⟨hsu.le, le_rfl⟩, rfl⟩
  have hy : γR s ∈ frontier V := by rw [hfr]; exact Or.inl ⟨_, ⟨le_rfl, hsu.le⟩, rfl⟩
  obtain ⟨f, hf, -, -⟩ := N4_5.exists_stripChart hJ hz₀Γ (by rw [hDeq]; exact hVb) hx hy
    (fun h => hsu.ne' (hR.2.1 h))
  rw [hDeq] at hf
  exact ⟨f, hf⟩

open LQGMetric.JordanMap in
include hL hR hL0 hR0 hco in
/-- **An unbounded pocket**: its frontier on the sphere is the two wall tails and `pole`, and it has
a strip chart from `pole` to its exit. -/
theorem unbounded_pocket {V : Set ℂ} (hV : V ∈ betweenComponents (range γR) (range γL))
    {s t : ℝ≥0} {u v : ℝ≥0∞} (hs : GW4Reg.IsPocketShape γR γL V s t u v) (hu : u = ⊤) :
    frontier (pt '' V) = pt '' (γR '' Ici s) ∪ pt '' (γL '' Ici t) ∪ {pole} ∧
    ∃ f, StripChart f (pt '' V) pole (pt (γR s)) := by
  have hfR := flowR hR hR0
  have hfL := flowR hL hL0
  obtain ⟨hWo, hWc, hWb⟩ := PocketShapeDet.mu_component_props hfR hfL hV
  have hfr := PocketShapeDet.frontier_mu_eq_of_unbounded_shape hfR hfL hco hV hs hu
  have hJ : IsJordanCurve (frontier (GB11Chart.mu '' V)) := by
    rw [hfr]; exact PocketShapeDet.isJordanCurve_of_unbounded_shape hfR hfL hco hV hs hu
  have hVH := pocket_sub_Hbar hV
  have htails : γR '' Ici s ∪ γL '' Ici t ⊆ QuantumZipper.Hbar :=
    union_subset ((image_subset_range _ _).trans (range_sub_Hbar hR))
      ((image_subset_range _ _).trans (range_sub_Hbar hL))
  have hsH : γR s ∈ QuantumZipper.Hbar := range_sub_Hbar hR ⟨s, rfl⟩
  constructor
  · rw [← image_Ψ hVH, ← Ψ.image_frontier, HydroBdry.frontier_pt_image hWo hWb, hfr, image_union,
      image_union, image_singleton, image_singleton, Ψ_zero, image_Ψ htails, image_union]
  · obtain ⟨z₀, hz₀⟩ := hWc.nonempty
    have hDeq := InteractingSLE.connectedComponentIn_compl_frontier_eq hWo hWc hz₀
    have hz₀Γ : z₀ ∈ (frontier (GB11Chart.mu '' V))ᶜ := fun h => (hWo.frontier_eq ▸ h).2 hz₀
    have h0 : (0 : ℂ) ∈ frontier (GB11Chart.mu '' V) := by rw [hfr]; exact Or.inr rfl
    have hy : GB11Chart.mu (γR s) ∈ frontier (GB11Chart.mu '' V) := by
      rw [hfr]; exact Or.inl ⟨γR s, Or.inl ⟨s, (le_refl s : s ∈ Ici s), rfl⟩, rfl⟩
    obtain ⟨f, hf, -, -⟩ := N4_5.exists_stripChart hJ hz₀Γ (by rw [hDeq]; exact hWb) h0 hy
      (GB11Chart.mu_ne_zero_of_mem_Hbar hsH).symm
    rw [hDeq] at hf
    have hg := N4_5E.stripChart_comp Ψ Ψ_diff hf (by rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h)
    rw [image_Ψ hVH, Ψ_zero, Ψ_mu hsH] at hg
    exact ⟨_, hg⟩

include hco in
theorem le_of_contact {r q s t : ℝ≥0} (hrq : γR r = γL q) (hst : γR s = γL t) (htq : t ≤ q) : s ≤ r := by
  by_contra h
  exact absurd ((hco r s q t hrq hst).1 (not_le.1 h)) (not_lt.2 htq)

include hco in
theorem le_of_contact' {r q u v : ℝ≥0} (hrq : γR r = γL q) (huv : γR u = γL v) (hqv : q ≤ v) : r ≤ u := by
  by_contra h
  exact absurd ((hco u r v q huv hrq).1 (not_le.1 h)) (not_lt.2 hqv)

/-- The entry of a pocket with upper wall time `u`. -/
def entryOf (γR : ℝ≥0 → ℂ) (u : ℝ≥0∞) : Sph := if u = ⊤ then pole else pt (γR u.toNNReal)

/-- The gap chamber of a shaped pocket. -/
def chamberOf (γR : ℝ≥0 → ℂ) (V : Set ℂ) (s : ℝ≥0) (u : ℝ≥0∞) : Chamber :=
  ⟨pt '' V, entryOf γR u, pt (γR s)⟩

include hL hR hL0 hR0 hco in
/-- **The gap chamber of a shaped pocket**, and its uniqueness. -/
theorem chord_gap_of {V : Set ℂ} (hV : V ∈ betweenComponents (range γR) (range γL))
    {s t : ℝ≥0} {u v : ℝ≥0∞} (hs : GW4Reg.IsPocketShape γR γL V s t u v) :
    (chamberOf γR V s u).gap (chordOf hL) (chordOf hR) ∧
      ∀ C' : Chamber, C'.gap (chordOf hL) (chordOf hR) → C'.U = pt '' V → C' = chamberOf γR V s u := by
  have hfR := flowR hR hR0
  have hfL := flowR hL hL0
  have hV' : V ∈ betweenComponents (chordOf hR).finiteTrace (chordOf hL).finiteTrace := by
    rwa [chordOf_finiteTrace, chordOf_finiteTrace]
  have hne : ∀ z : ℂ, pt z ≠ pole := fun z => OnePoint.coe_ne_infty z
  have hendR : ∀ r : ℝ≥0, s ≤ r → (r : ℝ≥0∞) ≤ u → ∀ q, γR r = γL q → r = s ∨ (r : ℝ≥0∞) = u :=
    fun r h1 h2 q hq => PocketShapeDet.contact_eq_endpoint hfR hfL hco hV hs h1 h2 hq
  have hrunL : ∀ x ∈ (chordOf hL).trace, _ := fun x hx => chord_run_ft hL hx
  have hrunR : ∀ x ∈ (chordOf hR).trace, _ := fun x hx => chord_run_ft hR hx
  unfold chamberOf entryOf
  rcases eq_or_ne u ⊤ with hu | hu
  · obtain ⟨hfr, f, hf⟩ := unbounded_pocket hL hR hL0 hR0 hco hV hs hu
    have hlL : pt (γR s) ∈ (chordOf hL).trace := by rw [hs.contact]; exact pt_mem_chord hL t
    have hprec : (chordOf hL).precedes (pt (γR s)) pole := chord_precedes_pole hL hlL
    rw [if_pos hu]
    refine ⟨⟨⟨f, hf⟩, ⟨V, hV', rfl⟩, hprec,
      chord_precedes_pole hR (pt_mem_chord hR s), ?_, ?_⟩, fun C' hC' hU =>
      chamber_eq_of hrunL hrunR hC' hU (hne _) hprec ?_ ?_⟩
    · show frontier (pt '' V) = ((chordOf hL).between (pt (γR s)) pole).trace ∪
        ((chordOf hR).between (pt (γR s)) pole).trace
      rw [trace_between_pole hR, hs.contact, trace_between_pole hL, hfr]
      ext x; simp only [mem_union]; tauto
    · show Disjoint ((chordOf hL).between (pt (γR s)) pole).openTrace
        ((chordOf hR).between (pt (γR s)) pole).openTrace
      rw [openTrace_between_pole hR, hs.contact, openTrace_between_pole hL, Set.disjoint_left]
      rintro _ ⟨_, ⟨q, -, rfl⟩, rfl⟩ ⟨_, ⟨r, hr, rfl⟩, hz⟩
      rcases hendR r (le_of_lt hr) (hu ▸ le_top) q (OnePoint.coe_injective hz) with h | h
      · exact absurd h (ne_of_gt hr)
      · exact absurd (h.trans hu) ENNReal.coe_ne_top
    · show pt (γR s) ∈ frontier (pt '' V) ∧ pole ∈ frontier (pt '' V)
      rw [hfr]
      exact ⟨Or.inl (Or.inl ⟨γR s, ⟨s, (le_refl s : s ∈ Ici s), rfl⟩, rfl⟩), Or.inr rfl⟩
    · show ∀ x ∈ frontier (pt '' V), _ → _ → x = pt (γR s) ∨ x = pole
      intro x hx hxL hxR
      rcases chord_cases hR hxR with rfl | ⟨r, rfl⟩
      · exact Or.inr rfl
      obtain ⟨q, hq⟩ : ∃ q, pt (γR r) = pt (γL q) := by
        rcases chord_cases hL hxL with h | h
        · exact absurd h (hne _)
        · exact h
      have hrq : γR r = γL q := OnePoint.coe_injective hq
      have hsr : s ≤ r := by
        rw [hfr] at hx
        rcases hx with (⟨_, ⟨r', hr', rfl⟩, h⟩ | ⟨_, ⟨q', hq', rfl⟩, h⟩) | h
        · exact (hR.2.1 (OnePoint.coe_injective h)) ▸ hr'
        · exact le_of_contact hco hrq hs.contact
            ((hL.2.1 (OnePoint.coe_injective (h.trans hq))) ▸ hq')
        · exact absurd h (hne _)
      rcases hendR r hsr (hu ▸ le_top) q hrq with h | h
      · exact Or.inl (by rw [h])
      · exact absurd (h.trans hu) ENNReal.coe_ne_top
  · obtain ⟨hfr, f, hf⟩ := bounded_pocket hL hR hL0 hR0 hco hV hs hu
    have hent := (hs.entry hu).1
    have hsu : s < u.toNNReal := by
      have := hs.lt
      rw [← ENNReal.coe_toNNReal hu] at this
      exact ENNReal.coe_lt_coe.1 this
    have htv : t < v.toNNReal := (hco s _ t _ hs.contact hent).1 hsu
    have hprec : (chordOf hL).precedes (pt (γR s)) (pt (γR u.toNNReal)) := by
      rw [hs.contact, hent]; exact (chord_precedes_pt hL t _).2 htv.le
    have hcoe : ∀ r : ℝ≥0, r ≤ u.toNNReal → (r : ℝ≥0∞) ≤ u := fun r h => by
      rw [← ENNReal.coe_toNNReal hu]; exact ENNReal.coe_le_coe.2 h
    rw [if_neg hu]
    refine ⟨⟨⟨f, hf⟩, ⟨V, hV', rfl⟩, hprec,
      (chord_precedes_pt hR s _).2 hsu.le, ?_, ?_⟩, fun C' hC' hU =>
      chamber_eq_of hrunL hrunR hC' hU (fun h => hsu.ne (hR.2.1 (OnePoint.coe_injective h)))
        hprec ?_ ?_⟩
    · show frontier (pt '' V) = ((chordOf hL).between (pt (γR s)) (pt (γR u.toNNReal))).trace ∪
        ((chordOf hR).between (pt (γR s)) (pt (γR u.toNNReal))).trace
      rw [trace_between hR hsu.le, hs.contact, hent, trace_between hL htv.le, hfr, union_comm]
    · show Disjoint ((chordOf hL).between (pt (γR s)) (pt (γR u.toNNReal))).openTrace
        ((chordOf hR).between (pt (γR s)) (pt (γR u.toNNReal))).openTrace
      rw [openTrace_between hR hsu, hs.contact, hent, openTrace_between hL htv, Set.disjoint_left]
      rintro _ ⟨_, ⟨q, -, rfl⟩, rfl⟩ ⟨_, ⟨r, hr, rfl⟩, hz⟩
      rcases hendR r hr.1.le (hcoe r hr.2.le) q (OnePoint.coe_injective hz) with h | h
      · exact absurd h (ne_of_gt hr.1)
      · exact absurd (ENNReal.coe_injective (h.trans (ENNReal.coe_toNNReal hu).symm)) (ne_of_lt hr.2)
    · show pt (γR s) ∈ frontier (pt '' V) ∧ pt (γR u.toNNReal) ∈ frontier (pt '' V)
      rw [hfr]
      exact ⟨Or.inl ⟨γR s, ⟨s, ⟨le_rfl, hsu.le⟩, rfl⟩, rfl⟩,
        Or.inl ⟨_, ⟨u.toNNReal, ⟨hsu.le, le_rfl⟩, rfl⟩, rfl⟩⟩
    · show ∀ x ∈ frontier (pt '' V), _ → _ → x = pt (γR s) ∨ x = pt (γR u.toNNReal)
      intro x hx hxL hxR
      rw [hfr] at hx
      rcases chord_cases hR hxR with rfl | ⟨r, rfl⟩
      · rcases hx with ⟨_, -, h⟩ | ⟨_, -, h⟩ <;> exact absurd h (hne _)
      obtain ⟨q, hq⟩ : ∃ q, pt (γR r) = pt (γL q) := by
        rcases chord_cases hL hxL with h | h
        · exact absurd h (hne _)
        · exact h
      have hrq : γR r = γL q := OnePoint.coe_injective hq
      have hb : s ≤ r ∧ r ≤ u.toNNReal := by
        rcases hx with ⟨_, ⟨r', hr', rfl⟩, h⟩ | ⟨_, ⟨q', hq', rfl⟩, h⟩
        · exact (hR.2.1 (OnePoint.coe_injective h)) ▸ hr'
        · have hqq : q' = q := hL.2.1 (OnePoint.coe_injective (h.trans hq))
          subst hqq
          exact ⟨le_of_contact hco hrq hs.contact hq'.1, le_of_contact' hco hrq hent hq'.2⟩
      rcases hendR r hb.1 (hcoe r hb.2) q hrq with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [ENNReal.coe_injective (h.trans (ENNReal.coe_toNNReal hu).symm)])

include hL hR hL0 hR0 hco in
/-- **The `gaps` clause of `FrontierCore`** for the chords of two proper curves with ordered contacts
and Leo's pocket shape. -/
theorem chord_gaps (hshape : GW4Reg.WalkPocketShape γR γL) :
    ∀ V ∈ betweenComponents (chordOf hR).finiteTrace (chordOf hL).finiteTrace,
      ∃! C ∈ {C : Chamber | C.gap (chordOf hL) (chordOf hR)}, C.U = pt '' V := by
  rw [chordOf_finiteTrace, chordOf_finiteTrace]
  intro V hV
  obtain ⟨s, t, u, v, hs⟩ := hshape.1 V hV
  obtain ⟨hgap, huniq⟩ := chord_gap_of hL hR hL0 hR0 hco hV hs
  exact ⟨_, ⟨hgap, rfl⟩, fun C' hC' => huniq C' hC'.1 hC'.2⟩

include hco in
theorem le_iff_of_contact {a b a' b' : ℝ≥0} (h : γR a = γL b) (h' : γR a' = γL b') :
    a ≤ a' ↔ b ≤ b' := by
  rw [← not_lt, ← not_lt, hco a' a b' b h' h]

include hL hR hL0 hR0 hco in
/-- **The `linear` clause of `FrontierCore`**: distinct gaps are ordered along the walks. -/
theorem chord_linear (hshape : GW4Reg.WalkPocketShape γR γL) :
    ∀ C D : Chamber, C.gap (chordOf hL) (chordOf hR) → D.gap (chordOf hL) (chordOf hR) → C ≠ D →
      (chordOf hL).precedes D.enter C.leave ∨ (chordOf hL).precedes C.enter D.leave := by
  have hform : ∀ C : Chamber, C.gap (chordOf hL) (chordOf hR) →
      ∃ V ∈ betweenComponents (range γR) (range γL), ∃ s t u v,
        GW4Reg.IsPocketShape γR γL V s t u v ∧ C = chamberOf γR V s u := by
    intro C hC
    obtain ⟨V, hV, hU⟩ := hC.2.1
    rw [chordOf_finiteTrace, chordOf_finiteTrace] at hV
    obtain ⟨s, t, u, v, hs⟩ := hshape.1 V hV
    exact ⟨V, hV, s, t, u, v, hs, (chord_gap_of hL hR hL0 hR0 hco hV hs).2 C hC hU⟩
  have key : ∀ {V W : Set ℂ} {s t s' t' : ℝ≥0} {u v u' v' : ℝ≥0∞},
      GW4Reg.IsPocketShape γR γL V s t u v → GW4Reg.IsPocketShape γR γL W s' t' u' v' →
      u' ≤ (s : ℝ≥0∞) → (chordOf hL).precedes (entryOf γR u') (pt (γR s)) := by
    intro V W s t s' t' u v u' v' hs hs' hle
    have hu' : u' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
    have hent := (hs'.entry hu').1
    have hle' : u'.toNNReal ≤ s := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hu']; exact hle
    unfold entryOf
    rw [if_neg hu', hent, hs.contact]
    exact (chord_precedes_pt hL _ _).2 ((le_iff_of_contact hco hent hs.contact).1 hle')
  intro C D hC hD hCD
  obtain ⟨V, hV, s, t, u, v, hs, rfl⟩ := hform C hC
  obtain ⟨W, hW, s', t', u', v', hs', rfl⟩ := hform D hD
  have hVW : V ≠ W := by rintro rfl; exact hCD ((chord_gap_of hL hR hL0 hR0 hco hV hs').2 _ hC rfl)
  rcases hshape.2.2 V hV W hW hVW s t u v s' t' u' v' hs hs' with h | h
  · exact Or.inl (key hs hs' h)
  · exact Or.inr (key hs' hs h)

end Pocket

end IGBlueprint.Lib.N15_1
