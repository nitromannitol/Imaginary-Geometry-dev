import MoT.S15A6E
import MoT.S11TA
import MoT.S13R3A
import MoT.GEN

/-!
# 15.A62, part G: a record is read from the beads with small labels

* `contact_eq`: if the excursions sit in the labelled family `r` as the entries of `J`, the contact chain for the field `h + b` is `J`'s part of `r`
  with `b` added to each field.
* `trunc_init`: if the beads with label below `δ` have together length at least `L`, then the record is read from them alone.
* `record_raise`, `sz_scale`: adding `b` multiplies all lengths by `e^{γ b/2}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A6

open MoT.Anc MoT.Sk15 MoT.S08A MoT.Anc8

variable {X Y : Type} {γ : ℝ}

/-- The entries with number in `J`. -/
def restr (J : Set ℕ) (r : RawChain X) : RawChain X := fun n => if n ∈ J then r n else none

/-- Add `b` to every field. -/
def raise (b : ℝ) (r : RawChain HField) : RawChain HField := r.map fun h => shift h b

theorem restr_univ (r : RawChain X) : restr univ r = r := funext fun n => ite_eq_left (mem_univ n)

section Trunc

variable {J : Set ℕ} {r : RawChain X} {f : X → ℝ≥0∞} {δ : ℝ} {L : ℝ≥0∞}

theorem restr_in {n : ℕ} (h : n ∈ J) : restr J r n = r n := ite_eq_left h
theorem restr_out {n : ℕ} (h : n ∉ J) : restr J r n = none := ite_eq_right h
theorem restr_lab {n : ℕ} (h : n ∈ J) : lab (restr J r) n = lab r n := by unfold lab; rw [restr_in h]
theorem restr_entry {n : ℕ} (h : n ∈ J) : entry f (restr J r) n = entry f r n := by unfold entry; rw [restr_in h]
theorem restr_some {n : ℕ} : (restr J r n).isSome ↔ n ∈ J ∧ (r n).isSome := by
  by_cases h : n ∈ J
  · rw [restr_in h]; simp [h]
  · rw [restr_out h]; simp [h]

/-- Below the label `δ` the prefixes are those of `r`. -/
theorem pre_small (hJ : ∀ n, (r n).isSome → lab r n < δ → n ∈ J) {n : ℕ} (hn : n ∈ J) (hl : lab r n < δ) :
    rawPre f (restr J r) n = rawPre f r n := by
  refine tsum_congr fun j => ?_
  rw [restr_lab hn]
  by_cases hj : (r j).isSome ∧ lab r j < lab r n
  · have h1 := hJ j hj.1 (hj.2.trans hl)
    rw [ite_eq_left hj, restr_lab h1, restr_in h1, ite_eq_left hj, restr_entry h1]
  · rw [ite_eq_right hj]
    by_cases h1 : j ∈ J
    · rw [restr_lab h1, restr_in h1, ite_eq_right hj]
    · rw [restr_out h1]; simp

/-- **The record is read from the entries with label below `δ`**, if their sizes sum to at least `L`. -/
theorem trunc_init (hJ : ∀ n, (r n).isSome → lab r n < δ → n ∈ J) (hL : L ≤ ∑' j, entry f (restr {n | lab r n < δ} r) j) :
    rawTrunc f L (restr J r) = rawTrunc f L (restr {n | lab r n < δ} r) := by
  funext n
  rcases hn : r n with _ | q
  · have h1 : ∀ I : Set ℕ, restr I r n = none := fun I => by unfold restr; rw [hn]; simp
    unfold rawTrunc; rw [h1, h1]; simp
  have hs : (r n).isSome := by rw [hn]; rfl
  by_cases hl : lab r n < δ
  · have h1 := hJ n hs hl
    have h2 : n ∈ {n | lab r n < δ} := hl
    unfold rawTrunc
    rw [pre_small hJ h1 hl, pre_small (J := {n | lab r n < δ}) (fun m _ hm => hm) h2 hl, restr_in h1, restr_in h2]
  · have h2 : n ∉ {n | lab r n < δ} := hl
    have h3 : rawTrunc f L (restr {n | lab r n < δ} r) n = none := by unfold rawTrunc; rw [restr_out h2]; simp
    rw [h3]
    by_cases h1 : n ∈ J
    · refine ite_eq_right (not_lt.2 (hL.trans (ENNReal.tsum_le_tsum fun j => ?_)))
      by_cases hj : (r j).isSome ∧ lab r j < δ
      · have h4 := hJ j hj.1 hj.2
        have h5 : j ∈ {n | lab r n < δ} := hj.2
        rw [restr_entry h5, restr_entry h4, restr_lab h4, restr_lab h1, restr_in h4,
          ite_eq_left ⟨hj.1, hj.2.trans_le (not_lt.1 hl)⟩]
      · have h6 : ¬ (restr {n | lab r n < δ} r j).isSome := fun h => hj ⟨(restr_some.1 h).2, (restr_some.1 h).1⟩
        have h7 : restr {n | lab r n < δ} r j = none := Option.not_isSome_iff_eq_none.1 h6
        unfold entry; rw [h7]; simp
    · unfold rawTrunc; rw [restr_out h1]; simp

end Trunc

/-! ### Maps of the marks -/

theorem lab_map' (g : X → Y) (r : RawChain X) (n : ℕ) : lab (r.map g) n = lab r n := by
  unfold lab RawChain.map; cases r n <;> rfl

theorem entry_map' (f : Y → ℝ≥0∞) (g : X → Y) (r : RawChain X) (n : ℕ) : entry f (r.map g) n = entry (f ∘ g) r n := by
  unfold entry RawChain.map; cases r n <;> rfl

theorem some_map' (g : X → Y) (r : RawChain X) (n : ℕ) : (r.map g n).isSome = (r n).isSome := by
  unfold RawChain.map; cases r n <;> rfl

theorem trunc_map' (f : Y → ℝ≥0∞) (g : X → Y) (L : ℝ≥0∞) (r : RawChain X) : rawTrunc f L (r.map g) = (rawTrunc (f ∘ g) L r).map g := by
  funext n
  have h : rawPre f (r.map g) n = rawPre (f ∘ g) r n := tsum_congr fun j => by rw [some_map', lab_map', lab_map', entry_map']
  show (if _ then _ else _) = Option.map _ (if _ then _ else _)
  rw [h]
  split_ifs <;> rfl

theorem map_map' {Z : Type} (g : X → Y) (g' : Y → Z) (r : RawChain X) : (r.map g).map g' = r.map (g' ∘ g) := by
  funext n; unfold RawChain.map; cases r n <;> rfl

theorem raise_raise (b c : ℝ) (r : RawChain HField) : raise b (raise c r) = raise (c + b) r := by
  unfold raise
  rw [map_map']
  congr 1; funext h; exact S11T.shift_shift h c b

/-- The left length of a bead for the field `h + b`. -/
def sz (γ b : ℝ) (h : HField) : ℝ≥0∞ := essLen γ .left (shift h b)

theorem record_raise (γ L b : ℝ) (r : RawChain HField) :
    record γ L (plainBeads γ (raise b r)) = plainBeads γ (raise b (rawTrunc (sz γ b) (ENNReal.ofReal L) r)) := by
  have h1 : (raise b r).map (Bead.of γ) = r.map (Bead.of γ ∘ fun h => shift h b) := map_map' _ _ _
  have h2 : ∀ s : RawChain HField, plainBeads γ (raise b s) = Chain.mk (s.map (Bead.of γ ∘ fun h => shift h b)) := fun s =>
    congrArg Chain.mk (map_map' _ _ _)
  rw [h2, h2]
  exact congrArg Chain.mk (trunc_map' _ _ _ _)

theorem bankTotal_shift (γ : ℝ) (h : HField) (b : ℝ) (s : Side) :
    bankTotal γ (shift h b) s = ENNReal.ofReal (Real.exp (γ / 2 * b)) * bankTotal γ h s := by
  rw [bankTotal_eq, bankTotal_eq]
  have h1 := S11T.qLenOn_shift (γ := γ) (isOpen_compl_singleton (x := (0 : ℝ))) h b
  show qLenOn γ _ (shift h b) _ = _ * qLenOn γ _ h _
  rw [h1, Measure.smul_apply, smul_eq_mul]

theorem sz_scale (γ b : ℝ) (h : HField) : sz γ b h = ENNReal.ofReal (Real.exp (γ / 2 * b)) * essLen γ .left h := by
  unfold sz essLen
  rw [← ENNReal.essSup_const_mul]
  refine essSup_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun a ha => ?_))
  show bankTotal γ (chg γ hWin (mulChart a) (shift h b)) .left = _ * bankTotal γ (chg γ hWin (mulChart a) h) .left
  rw [chg_shift (conf_mul_half ha), bankTotal_shift]

/-- The length of the beads with label below `δ`. -/
def tot (γ δ b : ℝ) (r : RawChain HField) : ℝ≥0∞ := ∑' j, entry (sz γ b) (labelsBelow δ r) j

theorem tot_scale (γ δ b : ℝ) (r : RawChain HField) :
    tot γ δ b r = ENNReal.ofReal (Real.exp (γ / 2 * b)) * ∑' j, entry (essLen γ .left) (labelsBelow δ r) j := by
  unfold tot
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  unfold entry
  cases labelsBelow δ r j with
  | none => simp
  | some q => exact sz_scale γ b q.2

/-- For almost every sample all sizes `tot γ δ b` tend to infinity with `b`. -/
theorem tot_large {w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∀ᵐ r ∂thinRaw γ w, ∀ δ : ℝ, 0 < δ → ∀ L : ℝ, ∀ᶠ b in atTop, ENNReal.ofReal L ≤ tot γ δ b r := by
  have h1 := MoT.GEN.ae_wedge_area_length hγ hw
  rw [show rawWedge γ w = thinRaw γ w from ite_eq_right (not_le.2 hw')] at h1
  filter_upwards [MoT.GEN.ae_thin hγ hw hw', h1] with r hr hl δ hδ L
  obtain ⟨i, hi, hli⟩ := hr.2.2.1 0 δ le_rfl hδ
  set m : ℝ≥0∞ := ∑' j, entry (essLen γ .left) (labelsBelow δ r) j with hm
  have hpos : 0 < m := by
    have h2 : 0 < entry (essLen γ .left) (labelsBelow δ r) i := by
      obtain ⟨⟨l, h⟩, e⟩ := Option.isSome_iff_exists.1 hi
      have e1 : labelsBelow δ r i = some (l, h) := (ite_eq_left hli.2).trans e
      have e2 : fieldAt r i = h := by simp [fieldAt, e]
      have h3 := ((hr.1 i hi).2.2 .left).1
      rw [e2] at h3
      unfold entry
      rw [e1]
      show 0 < essLen γ .left h
      rwa [← beadLen_of, beadLen_eq fun a ha => S13R3.bank_dil (hl i l h e).2.1 ha .left]
    exact h2.trans_le (ENNReal.le_tsum i)
  by_cases hinf : m = ⊤
  · refine Eventually.of_forall fun b => ?_
    rw [tot_scale, ← hm, hinf, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne']
    exact le_top
  have hm0 : 0 < m.toReal := ENNReal.toReal_pos hpos.ne' hinf
  have h4 : Tendsto (fun b : ℝ => Real.exp (γ / 2 * b) * m.toReal) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by linarith [hγ.1] : 0 < γ / 2))).atTop_mul_const hm0
  filter_upwards [h4.eventually_ge_atTop L] with b hb
  rw [tot_scale, ← hm]
  refine (ENNReal.ofReal_le_ofReal hb).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal hinf]

/-- **Reading a record from the small labels.** -/
theorem record_small {L δ b : ℝ} {J : Set ℕ} {r : RawChain HField} (hJ : ∀ n, (r n).isSome → lab r n < δ → n ∈ J)
    (hL : ENNReal.ofReal L ≤ tot γ δ b r) :
    record γ L (plainBeads γ (raise b (restr J r))) = record γ L (plainBeads γ (raise b (labelsBelow δ r))) := by
  rw [record_raise, record_raise, trunc_init hJ hL]; rfl

/-! ### The contact chain -/

theorem of_shift {h h' : HField} (e : Bead.of γ h = Bead.of γ h') (b : ℝ) : Bead.of γ (shift h b) = Bead.of γ (shift h' b) := by
  obtain ⟨α, hα, h1⟩ := (DBead.mk_eq_iff γ _ _).1 e
  have h2 : h' = chg γ hWin (mulChart α) h := congrArg Prod.fst h1
  refine (DBead.mk_eq_iff γ _ _).2 ⟨α, hα, Prod.ext ?_ (funext fun i => i.elim0)⟩
  show shift h' b = chg γ hWin (mulChart α) (shift h b)
  rw [chg_shift (conf_mul_half hα), h2]

/-- **The contact chain for the field `hp + b`** is an initial part of the labelled family, with `b` added. -/
theorem contact_eq {a : Stage} {T : ℝ≥0} (h : Chord a) (h0 : 0 < T) (hT : T ∈ zeros a) {hp : HField} {r : RawChain HField}
    {e : ArcGap a T → ℕ} (hS : ∀ (F : ArcGap a T → ℂ → ℂ) (x y : ArcGap a T → ℝ → ℝ), (∀ g, ArcChart g (F g) (x g) (y g)) →
      Anc6.SitsIn ArcGap.before (fun g => Bead.of γ (chartField γ hp (F g))) r e) (b : ℝ) :
    contactChain γ (a.η T).re (a.segment T) (shift hp b) = plainBeads γ (raise b (restr (range e) r)) := by
  obtain ⟨F, x, y, hF, C, ⟨E, h1, h2⟩, hC⟩ := contact_chain (γ := γ) h h0 hT (shift hp b)
  have hs := hS F x y hF
  rw [hC]
  set D : RawChain (Bead γ) := (restr (range e) r).map (Bead.of γ ∘ fun h => shift h b) with hD
  have e1 : plainBeads γ (raise b (restr (range e) r)) = Chain.mk D := congrArg Chain.mk (map_map' _ _ _)
  rw [e1]
  have hDs : ∀ n, (D n).isSome ↔ n ∈ range e := fun n => by
    rw [hD, some_map', restr_some]
    exact ⟨fun h => h.1, fun h => ⟨h, by obtain ⟨g, rfl⟩ := h; exact hs.some g⟩⟩
  have hDv : ∀ (g : ArcGap a T) (h3 : (D (e g)).isSome),
      (D (e g)).get h3 = (lab r (e g), Bead.of γ (shift (fieldAt r (e g)) b)) := fun g h3 => by
    obtain ⟨⟨l, k⟩, hk⟩ := Option.isSome_iff_exists.1 (hs.some g)
    have h4 : D (e g) = some (l, Bead.of γ (shift k b)) := by
      show Option.map _ (restr (range e) r (e g)) = _
      rw [restr_in (mem_range_self g), hk]; rfl
    simp [h4, lab, fieldAt, hk]
  let E' : ArcGap a T ≃ {n // (D n).isSome} := (Equiv.ofInjective e hs.inj).trans (Equiv.subtypeEquivRight fun n => (hDs n).symm)
  have hEv : ∀ g, (D (E' g).1).get (E' g).2 = (lab r (e g), Bead.of γ (shift (fieldAt r (e g)) b)) := fun g => hDv g (E' g).2
  refine Quotient.sound ⟨E.trans E', fun n => ?_, fun n m => ?_⟩
  · refine (h1 n).trans (Eq.trans ?_ (congrArg Prod.snd (hEv (E n))).symm)
    show Bead.of γ (chartField γ (shift hp b) (F (E n))) = _
    rw [chartField_shift (hF _).conf]
    exact of_shift (hs.mark_eq (E n)) b
  · refine (h2 n m).trans ((hs.order _ _).trans (iff_of_eq ?_))
    exact (congrArg₂ (· < ·) (congrArg Prod.fst (hEv (E n))) (congrArg Prod.fst (hEv (E m)))).symm

end MoT.S15A6
