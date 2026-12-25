import MoT.S12NC
import MoT.S05M5B
import MoT.S05M5C

/-!
# 12.E3, part D: Borel labels for an ordered chain of beads, read on one bank

As in 5.M5, but the chart of a bead is fixed by the length of its bank `t` alone, so that nothing is asked of the area: the unit interval of the
bank has half of a finite length, or length one. `code t : Chain (Bead γ) → RawChain HField` is Borel; on chains of beads with the rule of dilations
on the bank `t` (`Ruled`), with positive lengths and finite prefix sums, the chain is a function of its code (`code_spec`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13R3

open MoT.S05M5

variable {γ : ℝ} {t : Side}

/-- Length of the bank `t` up to the distance `r`. -/
def upto (γ : ℝ) (t : Side) (r : ℝ) (h : HField) : ℝ≥0∞ := bankLen γ h t (Ioo 0 r)

theorem measurable_bankLen (γ : ℝ) (t : Side) {B : Set ℝ} (hB : MeasurableSet B) : Measurable fun h : HField => bankLen γ h t B := by
  have hm : Measurable fun x : ℝ => t.sign * x := measurable_const_mul _
  have e : (fun h : HField => bankLen γ h t B) = fun h => qLen γ h ((fun x => t.sign * x) ⁻¹' (B ∩ Ioi 0)) := funext fun h => by
    rw [bankLen, Measure.restrict_apply hB, Measure.map_apply hm (hB.inter measurableSet_Ioi)]
  rw [e]
  exact (Measure.measurable_coe (hm (hB.inter measurableSet_Ioi))).comp (S12N.meas_len γ)

/-- The length which the unit interval of the bank is to have. -/
def aim (γ : ℝ) (t : Side) (h : HField) : ℝ≥0∞ := if bankTotal γ h t < ⊤ then bankTotal γ h t / 2 else 1

theorem measurable_aim : Measurable (aim γ t) :=
  Measurable.ite (measurableSet_lt (measurable_bank γ t) measurable_const) ((measurable_bank γ t).div_const 2) measurable_const

def rat0 (γ : ℝ) (t : Side) (h : HField) : ℝ≥0∞ :=
  ⨅ q : ℚ, if 0 < q ∧ aim γ t h < upto γ t (q : ℝ) h then ENNReal.ofReal (q : ℝ) else ⊤

theorem measurable_rat0 : Measurable (rat0 γ t) := by
  refine Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_const
  exact (MeasurableSet.const _).inter (measurableSet_lt measurable_aim (measurable_bankLen γ t measurableSet_Ioo))

/-- The distance at which the length is reached; `1` if there is none. -/
def dist1 (γ : ℝ) (t : Side) (h : HField) : ℝ := if 0 < (rat0 γ t h).toReal then (rat0 γ t h).toReal else 1

theorem dist1_pos (h : HField) : 0 < dist1 γ t h := by unfold dist1; split_ifs with h; exacts [h, one_pos]

theorem measurable_dist1 : Measurable (dist1 γ t) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_rat0.ennreal_toReal) measurable_rat0.ennreal_toReal measurable_const

theorem upto_mono (h : HField) {a b : ℝ} (hab : a ≤ b) : upto γ t a h ≤ upto γ t b h := measure_mono (Ioo_subset_Ioo_right hab)

theorem dist1_eq {h : HField} {a : ℝ} (ha : 0 < a) (h1 : upto γ t a h = aim γ t h) (h2 : ∀ b, a < b → upto γ t a h < upto γ t b h) :
    dist1 γ t h = a := by
  have e : rat0 γ t h = ENNReal.ofReal a := by
    refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf fun q => ?_)
    · obtain ⟨b, -, hb1, hb2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
      have hab : a < b := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha.le).1 hb1
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
      have hq0 : (0 : ℝ) < q := ha.trans hq1
      refine (iInf_le _ q).trans_lt ?_
      rw [ite_eq_left ⟨by exact_mod_cast hq0, h1 ▸ h2 q hq1⟩]
      exact (ENNReal.ofReal_le_ofReal hq2.le).trans_lt hb2
    · split_ifs with hq
      · refine ENNReal.ofReal_le_ofReal (not_lt.1 fun h' => ?_)
        exact absurd (hq.2.trans_le ((upto_mono h h'.le).trans h1.le)) (lt_irrefl _)
      · exact le_top
  unfold dist1
  rw [e, ENNReal.toReal_ofReal ha.le, ite_eq_left ha]

/-! ## The normal form -/

/-- The bead in the chart of its length. -/
def nrm (γ : ℝ) (t : Side) (p : Dec hWin 0) : Dec hWin 0 := mulDec γ ((dist1 γ t p.1 : ℝ) : ℂ) p

theorem measurable_nrm : Measurable (nrm γ t) := measurable_mulDec (measurable_dist1.comp measurable_fst) (fun _ => dist1_pos _) measurable_id

theorem measurable_nrmAct : Measurable fun q : Dec hWin 0 × ℝ => nrm γ t (act γ q.2 q.1) :=
  measurable_nrm.comp (measurable_act measurable_snd measurable_fst)

def mean (γ : ℝ) (t : Side) (p : Dec hWin 0) : Dec hWin 0 := pick (nu.map fun x => nrm γ t (act γ x p))

theorem measurable_mean : Measurable (mean γ t) := by
  refine measurable_pick.comp ?_
  have h : (fun p : Dec hWin 0 => nu.map fun x => nrm γ t (act γ x p)) =
      fun p => (nu.map (Prod.mk p)).map fun q : Dec hWin 0 × ℝ => nrm γ t (act γ q.2 q.1) := by
    funext p; rw [Measure.map_map measurable_nrmAct measurable_prodMk_left]; rfl
  rw [h]
  have h1 : Measurable fun p : Dec hWin 0 => nu.map (Prod.mk p) := Measurable.map_prodMk_left
  exact (Measure.measurable_map _ measurable_nrmAct).comp h1

theorem mean_eq {p y : Dec hWin 0} (h : ∀ᵐ x : ℝ, nrm γ t (act γ x p) = y) : mean γ t p = y := by
  have := std_dec (n := 0)
  have hm : Measurable fun x : ℝ => nrm γ t (act γ x p) := measurable_nrm.comp (measurable_act measurable_id measurable_const)
  have : IsProbabilityMeasure (nu.map fun x => nrm γ t (act γ x p)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
  exact pick_eq _ _ ((ae_map_iff hm.aemeasurable (measurableSet_singleton y)).2 (ae_nu.2 h))

def Flat (γ : ℝ) (t : Side) (p : Dec hWin 0) : Prop := ∀ᵐ x : ℝ, nrm γ t (act γ x p) = mean γ t p

theorem measurableSet_flat : MeasurableSet {p : Dec hWin 0 | Flat γ t p} := by
  have := std_dec (n := 0)
  have hE : MeasurableSet {q : Dec hWin 0 × ℝ | nrm γ t (act γ q.2 q.1) = mean γ t q.1} :=
    measurableSet_eq_fun measurable_nrmAct (measurable_mean.comp measurable_fst)
  have h := measurable_measure_prodMk_left (ν := nu) hE.compl
  convert h (measurableSet_singleton 0) using 1
  ext p
  exact (ae_nu (p := fun x => nrm γ t (act γ x p) = mean γ t p)).symm

theorem flat_act {p : Dec hWin 0} (h : Flat γ t p) (u : ℝ) : Flat γ t (act γ u p) ∧ mean γ t (act γ u p) = mean γ t p := by
  have h1 : ∀ᵐ x : ℝ, nrm γ t (act γ x (act γ u p)) = mean γ t p := by
    have := (measurePreserving_add_left volume u).quasiMeasurePreserving.ae h
    filter_upwards [this] with x hx
    rw [act_act]; exact hx
  have h2 := mean_eq h1
  exact ⟨by unfold Flat; rw [h2]; exact h1, h2⟩

theorem flat_act_iff (p : Dec hWin 0) (u : ℝ) : Flat γ t (act γ u p) ↔ Flat γ t p := by
  refine ⟨fun h => ?_, fun h => (flat_act h u).1⟩
  have h1 := (flat_act h (-u)).1
  rw [act_act, add_neg_cancel] at h1
  have e : act γ 0 p = p := by unfold act; rw [Real.exp_zero, Complex.ofReal_one, mulDec_one]
  rwa [e] at h1

def nform0 (γ : ℝ) (t : Side) (p : Dec hWin 0) : HField := if Flat γ t p then (mean γ t p).1 else 0

theorem nform0_act (p : Dec hWin 0) (u : ℝ) : nform0 γ t (act γ u p) = nform0 γ t p := by
  unfold nform0
  by_cases h : Flat γ t p
  · rw [ite_eq_left h, ite_eq_left (flat_act h u).1, (flat_act h u).2]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((flat_act_iff p u).1 h')]

/-- **The normal form of a bead**, a Borel function on surfaces. -/
def nform (γ : ℝ) (t : Side) : Bead γ → HField :=
  Quot.lift (nform0 γ t) fun p q h => by obtain ⟨x, rfl⟩ := sameDisk_act h; rw [nform0_act]

theorem measurable_nform : Measurable (nform γ t) := fun _ hs =>
  (Measurable.ite measurableSet_flat (measurable_fst.comp measurable_mean) measurable_const) hs

/-! ## Beads with the rule of dilations -/

/-- The length of the bank `t` follows all dilations, and is finite, continuous and strictly increasing from the opening. -/
structure Ruled (γ : ℝ) (t : Side) (g : HField) : Prop where
  rule : ∀ a : ℝ, 0 < a → ∀ r : ℝ, 0 < r → upto γ t r (chg γ hWin (mulChart (a : ℂ)) g) = upto γ t (a * r) g
  all : ∀ a : ℝ, 0 < a → bankTotal γ (chg γ hWin (mulChart (a : ℂ)) g) t = bankTotal γ g t
  strict : ∀ a b : ℝ, 0 ≤ a → a < b → upto γ t a g < upto γ t b g
  onto : ∀ l : ℝ≥0∞, 0 < l → l < bankTotal γ g t → ∃ a : ℝ, 0 < a ∧ upto γ t a g = l

variable {g : HField}

theorem Ruled.pos (hg : Ruled γ t g) : 0 < bankTotal γ g t :=
  (bot_le.trans_lt (hg.strict 0 1 le_rfl one_pos)).trans_le (measure_mono (subset_univ _))

theorem Ruled.exists_dist (hg : Ruled γ t g) : ∃ ρ : ℝ, 0 < ρ ∧ upto γ t ρ g = aim γ t g := by
  refine hg.onto _ ?_ ?_
  · unfold aim; split_ifs with h
    · exact ENNReal.div_pos hg.pos.ne' ENNReal.ofNat_ne_top
    · exact one_pos
  · unfold aim; split_ifs with h
    · exact ENNReal.half_lt_self hg.pos.ne' h.ne
    · rw [not_lt_top_iff.1 h]; exact ENNReal.one_lt_top

theorem Ruled.act_eq (hg : Ruled γ t g) {ρ : ℝ} (hρ : 0 < ρ) (h : upto γ t ρ g = aim γ t g) (x : ℝ) :
    nrm γ t (act γ x (g, Fin.elim0)) = mulDec γ (ρ : ℂ) (g, Fin.elim0) := by
  have hx := Real.exp_pos x
  have h1 : dist1 γ t (act γ x (g, Fin.elim0)).1 = (Real.exp x)⁻¹ * ρ := by
    have hq : 0 < (Real.exp x)⁻¹ * ρ := mul_pos (inv_pos.2 hx) hρ
    have hm : ∀ r, 0 < r → upto γ t r (act γ x (g, Fin.elim0)).1 = upto γ t (Real.exp x * r) g := hg.rule _ hx
    refine dist1_eq hq ?_ fun b hb => ?_
    · rw [hm _ hq, mul_inv_cancel_left₀ hx.ne', h]
      have e := hg.all _ hx
      show aim γ t g = aim γ t (chg γ hWin (mulChart ((Real.exp x : ℝ) : ℂ)) g)
      unfold aim; rw [e]
    · rw [hm _ hq, hm _ (hq.trans hb), mul_inv_cancel_left₀ hx.ne']
      refine hg.strict _ _ hρ.le ?_
      calc ρ = Real.exp x * ((Real.exp x)⁻¹ * ρ) := (mul_inv_cancel_left₀ hx.ne' _).symm
        _ < _ := mul_lt_mul_of_pos_left hb hx
  unfold nrm
  rw [h1]
  unfold act
  rw [mulDec_mul γ (Complex.ofReal_ne_zero.2 hx.ne') (Complex.ofReal_ne_zero.2 (mul_pos (inv_pos.2 hx) hρ).ne')
    (conf_mul_half hx) (conf_mul_half (mul_pos (inv_pos.2 hx) hρ)), ← Complex.ofReal_mul, mul_inv_cancel_left₀ hx.ne']

/-- For such a bead the normal form is the bead in one of its charts. -/
theorem Ruled.nform_eq (hg : Ruled γ t g) : ∃ ρ : ℝ, 0 < ρ ∧ nform γ t (Bead.of γ g) = chg γ hWin (mulChart (ρ : ℂ)) g := by
  obtain ⟨ρ, hρ, h⟩ := hg.exists_dist
  have h1 : ∀ᵐ x : ℝ, nrm γ t (act γ x (g, Fin.elim0)) = mulDec γ (ρ : ℂ) (g, Fin.elim0) := ae_of_all _ (hg.act_eq hρ h)
  have h2 := mean_eq h1
  refine ⟨ρ, hρ, ?_⟩
  have h3 : Flat γ t (g, Fin.elim0) := by unfold Flat; rw [h2]; exact h1
  show nform0 γ t (g, Fin.elim0) = _
  unfold nform0; rw [ite_eq_left h3, h2]; rfl

theorem Ruled.of_nform (hg : Ruled γ t g) : Bead.of γ (nform γ t (Bead.of γ g)) = Bead.of γ g := by
  obtain ⟨ρ, hρ, e⟩ := hg.nform_eq
  rw [e]
  have e1 : Bead.of γ (chg γ hWin (mulChart (ρ : ℂ)) g) = DBead.mk γ (mulDec γ (ρ : ℂ) (g, Fin.elim0)) :=
    congrArg (DBead.mk γ) (Prod.ext rfl (funext fun i => i.elim0))
  rw [e1]
  exact ((DBead.mk_eq_iff γ (g, Fin.elim0) (mulDec γ (ρ : ℂ) (g, Fin.elim0))).2 ⟨ρ, hρ, rfl⟩).symm

/-! ## Chains -/

/-- The length of the bank `t` of a surface. -/
def leng (γ : ℝ) (t : Side) (b : Bead γ) : ℝ≥0∞ := bankTotal γ (nform γ t b) t

theorem measurable_leng : Measurable (leng γ t) := (measurable_bank γ t).comp measurable_nform

theorem Ruled.leng_eq (hg : Ruled γ t g) : leng γ t (Bead.of γ g) = bankTotal γ g t := by
  obtain ⟨ρ, hρ, e⟩ := hg.nform_eq
  unfold leng; rw [e]; exact hg.all ρ hρ

/-- **The code of an ordered chain**, a Borel function on the quotient. -/
def code (γ : ℝ) (t : Side) : Chain (Bead γ) → RawChain HField := Quotient.lift (recd (leng γ t) (nform γ t)) fun _ _ h => recd_congr h

theorem measurable_code : Measurable (code γ t) := fun _ hs => measurable_recd measurable_leng measurable_nform hs

/-- **The chain is a function of its code.** -/
theorem code_spec {r : RawChain HField} (hr : ∀ i : Occ r, Ruled γ t (ob r i)) (hf : ∀ i : Occ r, pre (fun h => bankTotal γ h t) r i < ⊤)
    (hi : ∀ i j : Occ r, lab r i = lab r j → i = j) : plainBeads γ (code γ t (plainBeads γ r)) = plainBeads γ r := by
  have H : Tidy (leng γ t) (r.map (Bead.of γ)) := by
    refine tidy_map (L := fun h => bankTotal γ h t) (Bead.of γ) r (fun j => (hr j).leng_eq.symm) ⟨fun i => (hr i).pos, hf, hi⟩
  have hB : ∀ i : Occ (r.map (Bead.of γ)), Bead.of γ (nform γ t (ob (r.map (Bead.of γ)) i)) = ob (r.map (Bead.of γ)) i := by
    intro i
    obtain ⟨j, rfl⟩ := (occMap (Bead.of γ) r).surjective i
    rw [ob_map]; exact (hr j).of_nform
  set r' := r.map (Bead.of γ)
  show plainBeads γ (recd (leng γ t) (nform γ t) r') = Chain.mk r'
  set u := recd (leng γ t) (nform γ t) r'
  obtain ⟨e, he⟩ : ∃ e : Occ r' ≃ Occ u, ∀ i : Occ r', ob u (e i) = nform γ t (ob r' i) ∧ lab u (e i) = (pre (leng γ t) r' i).toReal ∧
      First (leng γ t) r' (e i) i := exists_recd_iso H
  have hlt : ∀ i j : Occ r', lab r' i < lab r' j ↔ lab u (e i) < lab u (e j) := fun i j => by
    rw [(he i).2.1, (he j).2.1, ENNReal.toReal_lt_toReal (H.fin i).ne (H.fin j).ne, pre_lt_iff H]
  refine Quotient.sound (SameChain.symm (sameChain_of_iso (e.trans (occMap _ u)) (fun i => ?_) fun i j => ?_))
  · rw [Equiv.trans_apply, ob_map, (he i).1, hB i]
  · rw [hlt i j, Equiv.trans_apply, Equiv.trans_apply]
    exact (lab_map (Bead.of γ) u (e i)).symm ▸ (lab_map (Bead.of γ) u (e j)).symm ▸ Iff.rfl

end MoT.S13R3
