import IGBlueprint.Lib.N11_1FinCloseB
import IGBlueprint.Lib.N4_5
import IGBlueprint.Rectangles

/-! # Node 11.1: the domains and the gates in the plane -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function Metric
open IGBlueprint.Lib.N11_1FinCov
open IGBlueprint.Lib.N11_1FinRail
open QuantumZipper.K3 (IsConformalOnto)

namespace IGBlueprint.Lib.N11_1FinGeo

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem pt_value {x : Sph} (h : x ≠ pole) : pt (value x) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

theorem pt_inj : Injective pt := OnePoint.coe_injective

theorem pt_open : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe

theorem half_ne {x : Sph} (h : x ∈ half) : x ≠ pole := by
  obtain ⟨z, -, rfl⟩ := h
  exact OnePoint.coe_ne_infty z

/-- The map of a good chord in the plane. -/
def fc (d : ChordData) : ℂ → ℂ := localCoord d.f

/-- The physical domain in the plane. -/
def dm (d : ChordData) : Set ℂ := fc d '' H

/-- The coordinate on the physical domain. -/
def nc (d : ChordData) : ℂ → ℂ := invFunOn (fc d) H

variable {d : ChordData}

theorem fc_pt (h : d.good) {z : ℂ} (hz : z ∈ H) : d.f (pt z) = pt (fc d z) ∧ fc d z ∈ H := by
  have h1 : d.f (pt z) ∈ half := h.2.2 (mem_image_of_mem _ (mem_image_of_mem _ hz))
  obtain ⟨w, hw, e⟩ := h1
  have : fc d z = w := by
    show value (d.f (pt z)) = w
    rw [← e]
    rfl
  rw [this]
  exact ⟨e.symm, hw⟩

theorem dm_H (h : d.good) : dm d ⊆ H := by
  rintro _ ⟨z, hz, rfl⟩
  exact (fc_pt h hz).2

theorem pt_dm (h : d.good) : pt '' dm d = d.region := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨pt z, mem_image_of_mem _ hz, (fc_pt h hz).1⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨fc d z, mem_image_of_mem _ hz, (fc_pt h hz).1.symm⟩

theorem fc_diff (h : d.good) : DifferentiableOn ℂ (fc d) H := fun z hz =>
  (h.2.1.1.2.2.2.2 z (mem_image_of_mem _ hz) (by
    rw [(fc_pt h hz).1]
    exact OnePoint.coe_ne_infty _)).differentiableWithinAt

theorem fc_inj (h : d.good) : InjOn (fc d) H := fun z hz w hw e => by
  refine pt_inj (h.2.1.1.2.2.1.injOn (mem_image_of_mem _ hz) (mem_image_of_mem _ hw) ?_)
  rw [(fc_pt h hz).1, (fc_pt h hw).1, e]

theorem fc_conf (h : d.good) : IsConformalOnto (fc d) H (dm d) where
  isOpen := QuantumZipper.isOpen_H
  diffOn := fc_diff h
  injOn := fc_inj h
  image_eq := rfl
  deriv_ne z hz := QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H (fc_diff h)
    (fc_inj h) hz

theorem dm_open (h : d.good) : IsOpen (dm d) := (fc_conf h).isOpen_target

theorem nc_mem {z : ℂ} (hz : z ∈ dm d) : nc d z ∈ H := invFunOn_mem hz

theorem fc_nc {z : ℂ} (hz : z ∈ dm d) : fc d (nc d z) = z := invFunOn_eq hz

theorem nc_fc (h : d.good) {z : ℂ} (hz : z ∈ H) : nc d (fc d z) = z :=
  fc_inj h (nc_mem (mem_image_of_mem _ hz)) hz (fc_nc (mem_image_of_mem _ hz))

/-- The inverse of a univalent map is holomorphic. -/
theorem inv_diff {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hi : InjOn f U) : DifferentiableOn ℂ (invFunOn f U) (f '' U) := by
  have h1 := QuantumZipper.CA.differentiableOn_univalentOPH_symm hU hf hi
  refine h1.congr ?_
  rintro _ ⟨z, hz, rfl⟩
  have h2 : f z ∈ f '' U := mem_image_of_mem _ hz
  refine hi (invFunOn_mem h2) ?_ ?_
  · exact (QuantumZipper.CA.univalentOPH hU hf hi).map_target h2
  · rw [invFunOn_eq h2]
    exact (QuantumZipper.CA.univalentOPH_apply_symm_apply hU hf hi h2).symm

theorem nc_cht (h : d.good) : Cht (dm d) (nc d) where
  op := dm_open h
  diff := inv_diff QuantumZipper.isOpen_H (fc_diff h) (fc_inj h)
  inj z hz w hw e := by rw [← fc_nc hz, ← fc_nc hw, e]
  up z hz := nc_mem hz
  prop K hK hKc := ⟨fc d '' K, image_mono hK, hKc.image_of_continuousOn
    ((fc_diff h).continuousOn.mono hK), fun z hz hzK => ⟨nc d z, hzK, fc_nc hz⟩⟩

/-! ### Gates -/

variable {n : ℕ} {P : Partition n} {N : ℕ} {B δ : ℝ}

theorem withRails_eq : withRails = tall := by
  ext z
  simp [withRails, tall, mem_J]

theorem rect_eq : rect = box J 0 1 := by
  ext z
  simp only [rect, box, mem_setOf_eq, mem_J]

/-- The gate in the half-plane. -/
def gp (P : Partition n) (i : Fin n) (z : ℂ) : ℂ := value (P.gate i z)

/-- The gate in the physical domain. -/
def gf (P : Partition n) (i : Fin n) (z : ℂ) : ℂ := value (P.place i z)

theorem gate_rail (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z.re ∈ J) (hr : z.im = 0 ∨ z.im = 1) :
    ∃ s : Side, ∃ x ∈ s.ray, P.gate i z = realPt x ∧ x ∉ P.d.w.marks := by
  refine (h.2.2.1 i).2.2.2.2.1 z ⟨?_, ?_⟩
  · rw [withRails_eq]
    exact ⟨hz, by rcases hr with h | h <;> rw [h] <;> norm_num⟩
  · rw [rect_eq]
    rintro ⟨-, h1, h2⟩
    rcases hr with h | h
    · exact h1.ne' h
    · exact h2.ne h

theorem gate_pt (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ tall) : P.gate i z = pt (gp P i z) := by
  refine (pt_value ?_).symm
  by_cases h1 : z ∈ box J 0 1
  · rw [← rect_eq] at h1
    exact half_ne ((h.2.2.1 i).2.2.1 h1)
  · have h2 : z.im = 0 ∨ z.im = 1 := by
      by_contra h3
      push Not at h3
      exact h1 ⟨hz.1, lt_of_le_of_ne hz.2.1 (Ne.symm h3.1), lt_of_le_of_ne hz.2.2 h3.2⟩
    obtain ⟨s, x, -, e, -⟩ := gate_rail h i hz.1 h2
    rw [e]
    exact OnePoint.coe_ne_infty _

theorem gp_up (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ box J 0 1) : gp P i z ∈ H := by
  have h1 : P.gate i z ∈ half := (h.2.2.1 i).2.2.1 (rect_eq ▸ hz)
  rw [gate_pt h i (box_tall hz)] at h1
  obtain ⟨w, hw, e⟩ := h1
  rwa [← pt_inj e]

theorem gp_rail (h : P.valid N B δ) (i : Fin n) : Rail (gp P i) where
  cont z hz := by
    have h1 := (h.2.2.1 i).1 z (withRails_eq ▸ hz)
    rw [withRails_eq] at h1
    refine (N4_5.continuousAt_value ?_).comp_continuousWithinAt h1
    rw [gate_pt h i hz]
    exact OnePoint.coe_ne_infty _
  diff := by
    have := (h.2.2.1 i).2.2.2.1
    rwa [rect_eq] at this
  inj z hz w hw e := by
    refine (h.2.2.1 i).2.1 (withRails_eq ▸ hz) (withRails_eq ▸ hw) ?_
    rw [gate_pt h i hz, gate_pt h i hw, e]
  up z hz := gp_up h i hz
  real z hz hr := by
    obtain ⟨s, x, -, e, -⟩ := gate_rail h i hz hr
    show (value (P.gate i z)).im = 0
    rw [e]
    exact Complex.ofReal_im x

theorem gf_eq (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ tall) :
    gf P i z = fc P.d (gp P i z) := by
  show value (P.d.f (P.gate i z)) = _
  rw [gate_pt h i hz]
  rfl

theorem gf_mem (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ box J 0 1) : gf P i z ∈ dm P.d := by
  rw [gf_eq h i (box_tall hz)]
  exact mem_image_of_mem _ (gp_up h i hz)

theorem nc_gf (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ box J 0 1) :
    nc P.d (gf P i z) = gp P i z := by
  rw [gf_eq h i (box_tall hz), nc_fc h.1 (gp_up h i hz)]

theorem gf_diff (h : P.valid N B δ) (i : Fin n) : DifferentiableOn ℂ (gf P i) (box J 0 1) :=
  ((fc_diff h.1).comp (gp_rail h i).diff fun _ hz => gp_up h i hz).congr
    fun _ hz => gf_eq h i (box_tall hz)

theorem gate_gt (h : P.valid N B δ) (i : Fin n) : Gt (dm P.d) (nc P.d) (gf P i) (gp P i) where
  ch := nc_cht h.1
  maps _ hz := gf_mem h i hz
  Fd := gf_diff h i
  eq _ hz := (nc_gf h i hz).symm
  rail := gp_rail h i

theorem place_eq (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ box J 0 1) :
    P.place i z = pt (gf P i z) := by
  show P.d.f (P.gate i z) = _
  rw [gate_pt h i (box_tall hz), (fc_pt h.1 (gp_up h i hz)).1, gf_eq h i (box_tall hz)]

theorem center_box : rCenter ∈ box J 0 1 := by
  simp only [rCenter, box, mem_setOf_eq, mem_J]
  norm_num

theorem ct_center : N11_1FinRail.ct = rCenter := by
  apply Complex.ext <;> simp [N11_1FinRail.ct, N11_1FinCov.cpt, rCenter]

theorem gate_size (h : P.valid N B δ) (i : Fin n) :
    δ ≤ ‖deriv (gf P i) rCenter‖ / ‖gf P i rCenter‖ := (h.2.2.1 i).2.2.2.2.2

/-- The union of the levels of the gates. -/
def zn (P : Partition n) (R : ℝ) : Set ℂ :=
  {z | ∃ i, |Real.log ‖z‖ - Real.log ‖gf P i rCenter‖| ≤ R}

theorem mem_band {l R : ℝ} {z : ℂ} (hz : z ≠ 0) :
    pt z ∈ band l R ↔ |Real.log ‖z‖ - l| ≤ R := by
  have h0 : pt z ≠ pt 0 := fun h => hz (pt_inj h)
  have hp : pt z ≠ pole := OnePoint.coe_ne_infty z
  have hl : level (pt z) = Real.log ‖z‖ := rfl
  simp only [band, mem_setOf_eq, high, low, h0, hp, false_or, hl, ne_eq, not_false_eq_true, true_and,
    not_lt, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

theorem mem_nearby (h : P.valid N B δ) {R : ℝ} {z : ℂ} (hz : z ≠ 0) :
    pt z ∈ P.nearby R ↔ z ∈ zn P R := by
  simp only [Partition.nearby, mem_iUnion, mem_band hz, zn, mem_setOf_eq]
  refine exists_congr fun i => ?_
  rw [place_eq h i center_box]
  rfl

end IGBlueprint.Lib.N11_1FinGeo
