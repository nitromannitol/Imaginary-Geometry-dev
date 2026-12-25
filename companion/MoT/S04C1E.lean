import QuantumZipper.Proofs.Zipper.FieldLawler3Refl
import MoT.S04C1A
import MoT.S03A5
import MoT.S03S2G

/-!
# 4.C1b, part E: the sizes of a bead by the lateral field and the radial path

On one event of probability one, for all maxima `m`: the length of a bank is `e^{γm/2} ∫ e^{(γ/2) hat(log|x|)} dν`, `ν` the length of the lateral field, and the same
for the area with `γ`. The lateral field has positive length and area on open sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C1

open MoT.S06O2 MoT.SRO3 MoT.Anc

variable {γ : ℝ}

theorem flat0 : FlatEdge hWin {0}ᶜ := ⟨isOpen_compl_singleton, fun _ _ => ⟨1, one_pos, by ext z; exact and_comm⟩⟩

/-! ## The sizes are Borel -/

theorem qLen_eq (γ : ℝ) (h : HField) : qLen γ h = edgeLen γ {0}ᶜ h := (edgeLen_half γ _ h).symm

theorem ray_open (s : Side) : IsOpen s.ray := by
  have : s.ray = (fun x : ℝ => s.sign * x) ⁻¹' Ioi 0 := rfl
  rw [this]; exact isOpen_Ioi.preimage (continuous_const_mul _)

theorem ray_ne (s : Side) : s.ray ⊆ {0}ᶜ := by
  rintro x hx rfl
  have h : 0 < s.sign * (0 : ℝ) := hx
  simp at h

theorem measurable_bank (γ : ℝ) (s : Side) : Measurable fun h : HField => bankTotal γ h s := by
  simp only [bankTotal_eq, qLen_eq]
  exact (Measure.measurable_coe (ray_open s).measurableSet).comp (S03A2M.edge_borel γ flat0).1

theorem measurable_area (γ : ℝ) : Measurable fun h : HField => qArea γ h univ :=
  (Measure.measurable_coe MeasurableSet.univ).comp (S03A2M.area_borel γ hWin).1

/-! ## The lateral field -/

theorem zero_good : GoodPath fun _ : ℝ => (0 : ℝ) := ⟨continuous_const, 0, le_rfl, fun x => by simp⟩

theorem aem_lat (γ : ℝ) : AEMeasurable (latField γ (U := hWin)) (gaussField hWin latH) :=
  aemeasurable_radField (X := fun (_ : HField) _ => 0) γ measurable_const measurable_id (Eventually.of_forall fun _ => zero_good)

theorem lat_class (γ : ℝ) : LocGFF hWin ((gaussField hWin latH).map (latField γ)) ∧
    LocGFFEdge hWin {0}ᶜ ((gaussField hWin latH).map (latField γ)) := by
  refine S03S2.half_rad γ (h := fun Y : HField => Y) measurable_id.aemeasurable ?_ (X := fun _ _ => 0) (fun _ => measurable_const)
    (Eventually.of_forall fun _ => continuous_const)
  rw [show (fun Y : HField => Y) = id from rfl, Measure.map_id]

/-- What almost every lateral field satisfies. -/
structure Base (γ : ℝ) (Y : HField) : Prop where
  area : S03A2.AreaWeyl γ (latField γ Y)
  edge : S03A2.EdgeWeyl γ {0}ᶜ (latField γ Y)
  area_pos : 0 < qArea γ (latField γ Y) (points hWin)
  edge_pos : ∀ s : Side, 0 < qLen γ (latField γ Y) s.ray

theorem base_ae (hγ : γ ∈ Ioo 0 2) : ∀ᵐ Y ∂gaussField hWin latH, Base γ Y := by
  obtain ⟨h1, h2⟩ := lat_class γ
  have hm := aem_lat γ
  filter_upwards [ae_of_ae_map hm (S03A2.area_class hγ _ _ h1), ae_of_ae_map hm (S03A2.edge_class hγ _ _ _ flat0 h2),
    ae_of_ae_map hm ((S03A5.diffuse_support hγ).1 _ _ h1), ae_of_ae_map hm ((S03A5.diffuse_support hγ).2 _ _ _ flat0 h2)] with Y a b c d
  refine ⟨a, b, c.2 _ subset_rfl hWin.isOpen ⟨Complex.I, ?_⟩, fun s => ?_⟩
  · show 0 < Complex.I.im; simp
  · rw [qLen_eq]
    refine d.2 _ (ray_ne s) (ray_open s) ?_
    cases s
    · exact ⟨-1, by show 0 < Side.sign _ * _; norm_num [Side.sign]⟩
    · exact ⟨1, by show 0 < Side.sign _ * _; norm_num [Side.sign]⟩

/-! ## The sizes of a bead -/

/-- The path on `ℂ` (or `ℝ`), and its weight. -/
def wt (c lam : ℝ) (b : TwoSided) {E : Type} [Norm E] (x : E) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (lam * hat 2 c b (Real.log ‖x‖)))

theorem bead_eq (c : ℝ) {b : TwoSided} (hb : GoodTwo b) (Y : HField) (m : ℝ) :
    beadOf γ c 2 ((b, Y), m) = latField γ Y + regular hWin fun z => m + hat 2 c b (Real.log ‖z‖) := by
  have h1 := good_max zero_le_two c m hb
  have hc : ContinuousOn (fun z : ℂ => m + hat 2 c b (Real.log ‖z‖)) (points hWin) :=
    (S03S2.log_cont ⟨_, h1.1⟩).mono fun _ hz => S03S2.half_nz hz
  show Y + regular hWin (rad γ fun x => m + hat 2 c b x) = Y + regular hWin (rad γ fun _ => 0) + _
  have hz : ContinuousOn (rad γ fun _ => (0 : ℝ)) (points hWin) :=
    (S03S2.rad_cont continuous_const (Q γ)).mono fun _ hz => S03S2.half_nz hz
  rw [add_assoc, ← S03S2.reg_add (S03S2.loc_cont hz) (S03S2.loc_cont hc)]
  congr 2; funext z; unfold rad; ring

theorem u_cont (c m : ℝ) {b : TwoSided} (hb : GoodTwo b) :
    ContinuousOn (fun z : ℂ => m + hat 2 c b (Real.log ‖z‖)) (points hWin ∪ onLine {0}ᶜ) :=
  (S03S2.log_cont ⟨_, (good_max zero_le_two c m hb).1⟩).mono S03S2.half_edge

theorem ofReal_split (lam m x : ℝ) : ENNReal.ofReal (Real.exp (lam * (m + x))) = ENNReal.ofReal (Real.exp (lam * m)) * ENNReal.ofReal (Real.exp (lam * x)) := by
  rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- The area of a bead. -/
theorem area_bead (c m : ℝ) {b : TwoSided} (hb : GoodTwo b) {Y : HField} (hY : Base γ Y) :
    qArea γ (beadOf γ c 2 ((b, Y), m)) univ = ENNReal.ofReal (Real.exp (γ * m)) * ∫⁻ z, wt c γ b z ∂qArea γ (latField γ Y) := by
  rw [bead_eq c hb, hY.area.weyl _ ((u_cont c m hb).mono subset_union_left), withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun z => ofReal_split _ _ _

/-- The length of a bank of a bead. -/
theorem bank_bead (c m : ℝ) {b : TwoSided} (hb : GoodTwo b) {Y : HField} (hY : Base γ Y) (s : Side) :
    bankTotal γ (beadOf γ c 2 ((b, Y), m)) s =
      ENNReal.ofReal (Real.exp (γ / 2 * m)) * ∫⁻ x, wt c (γ / 2) b x ∂(qLen γ (latField γ Y)).restrict s.ray := by
  rw [bankTotal_eq, qLen_eq, qLen_eq, bead_eq c hb, hY.edge.weyl _ (u_cont c m hb), withDensity_apply _ (ray_open s).measurableSet,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [ofReal_split, wt, Complex.norm_real]

/-- An integral of the weight is positive. -/
theorem wt_pos (c lam : ℝ) {b : TwoSided} {E : Type} [Norm E] [MeasurableSpace E] (hn : Measurable fun x : E => ‖x‖)
    {ν : Measure E} (hν : ν ≠ 0) : 0 < ∫⁻ x, wt c lam b x ∂ν := by
  have hm : Measurable fun x : E => wt c lam b x :=
    (Real.measurable_exp.comp (((measurable_hat 2 c).comp (measurable_const.prodMk (Real.measurable_log.comp hn))).const_mul lam)).ennreal_ofReal
  have hs : Function.support (fun x : E => wt c lam b x) = univ :=
    eq_univ_of_forall fun x => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  rw [lintegral_pos_iff_support hm, hs]
  exact pos_iff_ne_zero.2 (Measure.measure_univ_ne_zero.2 hν)

end MoT.S04C1
