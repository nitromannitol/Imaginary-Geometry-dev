import MoT.S15A1H

/-!
# 15.A1: the contact chosen by the local time

Clock: `ex_clock` (E). Mass of `{x_s < 1}`: `mm 1`, positive and finite (F). Occupation formula: `occ` (H), with the constant `Cst = (1-p) mm 1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A1

open MoT.Anc MoT.Sk15 MoT.S15A22

/-- The labels which carry a gap are countable. -/
theorem countable_gaps {F : Set ℝ≥0} {l : ℝ≥0 → ℝ≥0} (h : Lev.IsClock F l) : {v | Lev.invL l v ≠ Lev.invR l v}.Countable := by
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun v => Ioo (Lev.invL l v) (Lev.invR l v)) ?_ (fun _ _ => isOpen_Ioo)
    fun v hv => nonempty_Ioo.2 (lt_of_le_of_ne (Pf.S02_B6b.invL_le_invR h v) hv)
  have key : ∀ v v' : ℝ≥0, v < v' → Disjoint (Ioo (Lev.invL l v) (Lev.invR l v)) (Ioo (Lev.invL l v') (Lev.invR l v')) := fun v v' hv => by
    have h1 : Lev.invR l v ≤ Lev.invL l v' := csInf_le (OrderBot.bddBelow {t | v < l t}) (show v < l (Lev.invL l v') by rwa [Pf.S02_B6b.l_invL h])
    exact disjoint_left.2 fun t ht ht' => ((ht.2.trans_le h1).trans ht'.1).false
  intro v _ v' _ hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact key v v' h1
  · exact (key v' v h1).symm

/-- The contact law has the mass `mm 1`. -/
theorem contact_mass {γ w : ℝ} {ℓ : Stage → ℝ≥0 → ℝ≥0} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hℓ : ContactClock γ w ℓ) : contactLaw γ w ℓ univ = mm γ w 1 := by
  have := prob_fwd hγ.1 w
  have := sfin
  have hE : MeasurableSet {q : ℝ≥0 × Stage | gp 1 (drv q.2) (Tv (bet γ w) q.1 (drv q.2)) ≠ 0} :=
    (measurable_const.prodMk (measurable_fst.prodMk (measurable_drv.comp measurable_snd))) (measurableSet_live (bet γ w))
  have e : ({q : ℝ≥0 × Stage | cX ℓ q.2 q.1 < 1} : Set _) =ᵐ[Lev.leb.prod (fwdLaw γ w)]
      {q : ℝ≥0 × Stage | gp 1 (drv q.2) (Tv (bet γ w) q.1 (drv q.2)) ≠ 0} := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_gd hγ hw hℓ)] with q h
    exact propext (lt_iff h one_pos q.1)
  rw [contactLaw, Measure.restrict_apply_univ, measure_congr e, Measure.prod_apply_symm hE, mm, mu, lintegral_map (measurable_SS1 _ _) measurable_drv]
  rfl

/-- **15.A1, the contact chosen by the local time.** The clock of the contacts exists. For every clock: `x_0 = 0`, `s ↦ x_s` is strictly increasing,
`T_{s-} = T_s` off a countable set; the measure of `{x_s < 1}` under `ds ⊗ P` is positive and finite; and given the path up to `T_v`, the mean occupation
of `x_s`, `s > v`, is `C f_v'(x) f_v(x)^{-p} dx` on `x > x_v`, `p = 2w/k`. -/
theorem n15_A1 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    (∃ ℓ, ContactClock γ w ℓ) ∧ ∃ C : ℝ, 0 < C ∧ ∀ ℓ, ContactClock γ w ℓ →
      (∀ᵐ a ∂fwdLaw γ w, cX ℓ a 0 = 0 ∧ StrictMono (cX ℓ a) ∧ {v | Lev.invL (ℓ a) v ≠ Lev.invR (ℓ a) v}.Countable) ∧
      (0 < contactLaw γ w ℓ univ ∧ contactLaw γ w ℓ univ < ⊤) ∧
      ∀ (v : ℝ≥0) (G : ℝ≥0 × Stage → ℝ≥0∞) (φ : ℝ → ℝ≥0∞), Measurable G → Measurable φ →
        ∫⁻ a, G (cT ℓ a v, stopStage a (cT ℓ a v)) * ∫⁻ s in Ioi v, φ (cX ℓ a s) ∂Lev.leb ∂fwdLaw γ w =
          ∫⁻ a, G (cT ℓ a v, stopStage a (cT ℓ a v)) * (∫⁻ x in Ioi (cX ℓ a v),
            φ x * ENNReal.ofReal (C * deriv (contactChart ℓ a v) x * contactChart ℓ a v x ^ (-(2 * w / γ ^ 2)))) ∂fwdLaw γ w := by
  have hb := (bet_mem hγ.1 hw hw').1
  have hm := mm_lt hγ hw hw'
  have hp := mm_pos hγ hw hw'
  refine ⟨ex_clock hγ hw hw', Cst γ w, mul_pos (mul_pos two_pos hb) (ENNReal.toReal_pos hp.ne' hm.ne), fun ℓ hℓ => ⟨?_, ?_, fun v G φ hG hφ => occ hγ hw hw' hℓ v hG hφ⟩⟩
  · filter_upwards [ae_gd hγ hw hℓ, ae_drv (ae_clock hγ.1 hw hw')] with a h h0
    exact ⟨cX_zero h h0.1, fun s v hsv => cX_lt h hsv, countable_gaps h.clock⟩
  · rw [contact_mass hγ hw hℓ]; exact ⟨hp, hm⟩

end MoT.S15A1
