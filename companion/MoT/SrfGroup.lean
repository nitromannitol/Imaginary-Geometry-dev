import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N21_2FinPush
import MoT.SrfChain

/-!
# Two embeddings of one surface: the equivalence is one (text §3: "Coordinate changes compose")

`SameDisk` and `SameSphere` are equivalence relations, so two decorated fields give the same bead
(sphere) exactly when they differ by a chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT

/-- The cocycle rule for `Q log |f'|`. -/
theorem chg_comp (γ : ℝ) {U V W : Window} {f g : ℂ → ℂ} (hf : Conf f V U) (hg : Conf g W V)
    (h : Fld U) : chg γ W g (chg γ V f h) = chg γ W (f ∘ g) h := by
  unfold chg
  rw [Lib.N4_6FieldCompose.pullAdd_comp hf.diff hf.inj hf.maps (hf.corr_cont γ) hg.diff hg.inj hg.maps
    (hg.corr_cont γ) h]
  refine Lib.N21_2Fin.pullAdd_congr_window h (fun _ _ => rfl) fun z hz => ?_
  have h1 := (hf.diff.differentiableAt (V.isOpen.mem_nhds (hg.maps hz))).hasDerivAt
  have h2 := (hg.diff.differentiableAt (W.isOpen.mem_nhds hz)).hasDerivAt
  have h3 : deriv (f ∘ g) z = deriv f (g z) * deriv g z := (h1.comp z h2).deriv
  simp only [corr, h3, norm_mul]
  rw [Real.log_mul (norm_ne_zero_iff.2 (hf.deriv_ne (hg.maps hz)))
    (norm_ne_zero_iff.2 (hg.deriv_ne hz)), mul_add]

theorem chg_id (γ : ℝ) {U : Window} (h : Fld U) : chg γ U id h = h := by
  unfold chg
  rw [Lib.N21_2Fin.pullAdd_congr_window (b := fun _ => 0) h (fun _ _ => rfl)
    (fun z _ => by simp [corr, deriv_id]), Lib.N21_2.pullAdd_id_restrict le_rfl]
  refine Lib.N25_2.fld_ext fun φ => ?_
  rw [Lib.N2_3R.restrictField_apply le_rfl]
  congr 1
  ext z
  rw [Lib.N2_3R.asTest_eq le_rfl]
  simp [Lib.N2_3R.incl, TestFunction.monoCLM_apply]

theorem conf_mul_half {a : ℝ} (ha : 0 < a) : Conf (mulChart a) hWin hWin where
  diff := (differentiable_id.const_mul (a : ℂ)).differentiableOn
  inj := (mul_right_injective₀ (Complex.ofReal_ne_zero.2 ha.ne')).injOn
  maps z hz := by
    have hz' : 0 < z.im := hz
    show 0 < ((a : ℂ) * z).im
    simpa using mul_pos ha hz'

theorem conf_mul_plane {a : ℂ} (ha : a ≠ 0) : Conf (mulChart a) ⊤ ⊤ where
  diff := (differentiable_id.const_mul a).differentiableOn
  inj := (mul_right_injective₀ ha).injOn
  maps _ _ := trivial

theorem continuous_mulSph {a : ℂ} (ha : a ≠ 0) : Continuous (atInfinity (mulChart a)) := by
  refine OnePoint.continuous_map (continuous_const.mul continuous_id) ?_
  rw [coclosedCompact_eq_cocompact]
  exact (Homeomorph.mulLeft₀ a ha).isClosedEmbedding.tendsto_cocompact

theorem mulSph_comp (a b : ℂ) :
    atInfinity (mulChart a) ∘ atInfinity (mulChart b) = atInfinity (mulChart (a * b)) := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (mul_assoc a b z).symm

theorem mulSph_one : atInfinity (mulChart 1) = id := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (one_mul z)

theorem mulDec_one (γ : ℝ) {U : Window} {n : ℕ} (p : Dec U n) : mulDec γ 1 p = p := by
  have h1 : mulChart 1 = id := funext fun z => one_mul z
  have h2 : atInfinity id = id := by rw [← h1]; exact mulSph_one
  unfold mulDec
  rw [inv_one, h1, chg_id]
  refine Prod.ext rfl (funext fun i => ?_)
  show (p.2 i).map (atInfinity id) = p.2 i
  rw [h2]
  exact Lib.N1_1.map_id _

theorem mulDec_mul (γ : ℝ) {U : Window} {n : ℕ} {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hca : Conf (mulChart a) U U) (hcb : Conf (mulChart b) U U) (p : Dec U n) :
    mulDec γ b (mulDec γ a p) = mulDec γ (a * b) p := by
  unfold mulDec
  refine Prod.ext ?_ (funext fun i => ?_)
  · show chg γ U (mulChart b) (chg γ U (mulChart a) p.1) = _
    rw [chg_comp γ hca hcb]
    congr 1
    exact funext fun z => (mul_assoc a b z).symm
  · show ((p.2 i).map (atInfinity (mulChart a⁻¹))).map (atInfinity (mulChart b⁻¹)) = _
    rw [Lib.N73_1Fin.map_map_univ _ (continuous_mulSph (inv_ne_zero ha))
      (continuous_mulSph (inv_ne_zero hb)), mulSph_comp, mul_inv, mul_comm]

theorem sameDisk_equivalence (γ : ℝ) (n : ℕ) : Equivalence (SameDisk γ (n := n)) where
  refl p := ⟨1, one_pos, by rw [Complex.ofReal_one, mulDec_one]⟩
  symm := by
    rintro p _ ⟨a, ha, rfl⟩
    have h0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    refine ⟨a⁻¹, inv_pos.2 ha, ?_⟩
    rw [mulDec_mul γ h0 (Complex.ofReal_ne_zero.2 (inv_pos.2 ha).ne') (conf_mul_half ha)
      (conf_mul_half (inv_pos.2 ha)), Complex.ofReal_inv, mul_inv_cancel₀ h0, mulDec_one]
  trans := by
    rintro p _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a * b, mul_pos ha hb, ?_⟩
    rw [mulDec_mul γ (Complex.ofReal_ne_zero.2 ha.ne') (Complex.ofReal_ne_zero.2 hb.ne')
      (conf_mul_half ha) (conf_mul_half hb), Complex.ofReal_mul]

theorem sameSphere_equivalence (γ : ℝ) (n : ℕ) : Equivalence (SameSphere γ (n := n)) where
  refl p := ⟨1, one_ne_zero, (mulDec_one γ p).symm⟩
  symm := by
    rintro p _ ⟨a, ha, rfl⟩
    refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
    rw [mulDec_mul γ ha (inv_ne_zero ha) (conf_mul_plane ha) (conf_mul_plane (inv_ne_zero ha)),
      mul_inv_cancel₀ ha, mulDec_one]
  trans := by
    rintro p _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_ne_zero ha hb, mulDec_mul γ ha hb (conf_mul_plane ha) (conf_mul_plane hb) p⟩

/-- Two decorated fields are the same bead exactly when they differ by a dilation. -/
theorem DBead.mk_eq_iff (γ : ℝ) {n : ℕ} (p q : Dec hWin n) :
    DBead.mk γ p = DBead.mk γ q ↔ SameDisk γ p q :=
  ⟨fun h => (sameDisk_equivalence γ n).eqvGen_iff.1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

theorem DSphere.mk_eq_iff (γ : ℝ) {n : ℕ} (p q : Dec ⊤ n) :
    DSphere.mk γ p = DSphere.mk γ q ↔ SameSphere γ p q :=
  ⟨fun h => (sameSphere_equivalence γ n).eqvGen_iff.1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

end MoT
