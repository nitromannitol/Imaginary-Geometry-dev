import IGBlueprint.Lib.N62_8FinBkStage
import IGBlueprint.Lib.N42_1FinFlowP

/-!
# Node 62.8: the heights on the first excursion of a stage

`bank_reading`: on the banks of the slit the restarted word has no weight, so its reading is the wall height.
`reg_banked`: a passage which runs along the path of a regular stage before its first return to the line has the flow line
heights, when the restarted field at the end of the piece has the heights of the restarted word.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N6_4Fin
open QuantumZipper (Hbar)

variable {γ : ℝ → ℂ} {F : ℂ → ℂ} {β : ℂ → ℝ} {A B : ℝ}

theorem Slit.reparam (S : Slit γ F β A B) {φ : ℝ → ℝ} (hc : ContinuousOn φ (Icc 0 1)) (hm : StrictMonoOn φ (Icc 0 1))
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) : Slit (fun s => γ (φ s)) F β A B := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hmap : MapsTo φ (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨h0 ▸ hm.monotoneOn z0 hs hs.1, h1 ▸ hm.monotoneOn hs z1 hs.2⟩
  have hpos : ∀ s ∈ Ioc (0 : ℝ) 1, φ s ∈ Ioc (0 : ℝ) 1 := fun s hs =>
    ⟨h0 ▸ hm z0 (Ioc_subset_Icc_self hs) hs.1, (hmap (Ioc_subset_Icc_self hs)).2⟩
  have him : (fun s => γ (φ s)) '' Ioc 0 1 = γ '' Ioc 0 1 := by
    ext z; constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨φ s, hpos s hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc zero_le_one hc (by rw [h0, h1]; exact Ioc_subset_Icc_self hs)
      refine ⟨r, ⟨lt_of_le_of_ne hr.1 fun h => ?_, hr.2⟩, rfl⟩
      rw [← h, h0] at hs; exact lt_irrefl _ hs.1
  have E := S.ext
  refine ⟨⟨E.neg, E.pos, E.cont, by rw [him]; exact E.bij, E.diff, E.inf, by rw [h1]; exact E.tip, E.left, E.right, E.low,
    E.high, E.top, E.bot, fun x hx => by rw [him]; exact E.mid x hx, E.injL, E.injR, E.injO⟩, S.plate, S.tame,
    S.cont.comp hc hmap, fun s hs r hr h => hm.injOn hs hr (S.inj (hmap hs) (hmap hr) h), by simp only [h0, S.zero],
    fun s hs => S.up _ (hpos s hs)⟩

variable {w : Word} {a : Stage} {t : ℝ≥0} {e : Side} {c : ℝ} {T : ℝ → ℝ}

theorem bank_free (hw : w.ordered) (h : Reg w a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life)
    (S : Slit γ (zipMap a t) β A B) (b : Bank γ (zipMap a t) e c T) {r : ℝ} (hr : r ∈ Ioo 0 c) :
    (a.reword w t).cum e r = 0 := by
  obtain ⟨W, -, hd, h1, h2, h3, h4, h5⟩ := h.alive ht0 ht
  have hfree : ∀ y ∈ Ioo 0 c, ∀ z, 0 < e.sign * z → Al W t z → img W t z ≠ e.sign * y := by
    intro y hy z _ hz he
    have h6 := h3 z hz
    rw [he] at h6
    have h7 := b.mem y (Ioo_subset_Icc_self hy)
    have h8 : zipMap a t ((e.sign * y : ℝ) : ℂ) = (z : ℂ) := by
      have := pt_zip (h.geo ht0 ht) (real_mem_Hbar (e.sign * y))
      exact OnePoint.coe_injective (this.trans h6)
    have h9 : 0 < T y := by
      have := b.anti (Ioo_subset_Icc_self hy) ⟨b.pos.le, le_rfl⟩ hy.2
      rwa [b.root] at this
    have h10 := S.up (T y) ⟨h9, h7.1.2⟩
    rw [← h7.2, h8, Complex.ofReal_im] at h10
    exact lt_irrefl _ h10
  obtain ⟨y, hy1, hy2⟩ := exists_between hr.2
  have hy : y ∈ Ioo 0 c := ⟨hr.1.trans hy1, hy2⟩
  unfold Word.cum
  refine Finset.sum_eq_zero fun i _ => ite_eq_right fun hle => ?_
  have hi := List.get_mem ((a.reword w t).atSide e) i
  generalize ((a.reword w t).atSide e).get i = q at hi hle
  rw [h4, atSide_pushed] at hi
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hi
  dsimp only at hle
  have h7 : e.sign * loc e W t m.1 < e.sign * (e.sign * y) := by
    rw [← mul_assoc, side_sq, one_mul]
    have : e.sign * loc e W t m.1 ≤ |loc e W t m.1| := by
      rw [← side_abs e]; exact le_abs_self _
    linarith
  obtain ⟨z, hz, ha, he'⟩ := hd.surj (ordered_side hw hm) h7
  exact hfree y hy z ((ordered_side hw hm).trans_lt hz) ha he'

/-- **The reading at the banks.** -/
theorem bank_reading {k : ℝ} {g : HField} (hw : w.ordered) (h : Reg w a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life)
    (S : Slit γ (zipMap a t) β A B) (hR : Reads k (a.reword w t) (a.active k g t))
    (b : Bank γ (zipMap a t) e c T) :
    boundaryValue (coordField hWin (zipMap a t) (zipArg a t) (chi k) g) {x | e.sign * x ∈ Ioo 0 c} (e.sign * lam k) := by
  have h1 : coordField hWin (zipMap a t) (zipArg a t) (chi k) g = a.active k g t := by
    refine N4_6FieldRead.pullAdd_congr_on g (fun z hz => zip_eq h ht hz) fun z _ => ?_
    simp only [zipArg]; ring
  have hinv : ∀ x : ℝ, e.sign * (e.sign * x) = x := fun x => by rw [← mul_assoc, side_sq, one_mul]
  have him : {x | e.sign * x ∈ Ioo 0 c} = (fun y => e.sign * y) '' Ioo 0 c := by
    ext x; constructor
    · exact fun hx => ⟨e.sign * x, hx, hinv x⟩
    · rintro ⟨y, hy, rfl⟩
      show e.sign * (e.sign * y) ∈ Ioo 0 c
      rw [hinv]; exact hy
  have h2 := hR e {x | e.sign * x ∈ Ioo 0 c} 0 ⟨isOpen_Ioo.preimage (by fun_prop), by
    rw [him]; exact (isConnected_Ioo b.pos).image _ (by fun_prop), fun x hx => hx.1, fun x hx => by
      have h3 : |x| = e.sign * x := by rw [← side_abs e, abs_of_pos hx.1]
      rw [h3]; exact bank_free hw h ht0 ht S b hx⟩
  rw [h1]
  rwa [add_zero, mul_one] at h2

/-- **The heights before the first return to the line.** -/
theorem reg_banked {k : ℝ} {g : HField} (hw : w.ordered) (h : Reg w a) (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life)
    (hup : ∀ s ∈ Ioc 0 t, 0 < (a.η s).im) (hR : Reads k (a.reword w t) (a.active k g t)) {p : Passage} {u : ℝ}
    (hu : 0 < u) {φ : ℝ → ℝ} (hc : ContinuousOn φ (Icc 0 u)) (hm : StrictMonoOn φ (Icc 0 u)) (h0 : φ 0 = 0)
    (h1 : φ u = t) (hp : ∀ s ∈ Icc 0 u, p.pos s = a.η (φ s).toNNReal) (ha : liftedSecants (Icc 0 u) p.pos p.arg)
    (hn : ∀ s ∈ Ioc 0 u, p.arg 0 s = (p.pos s).arg) (ho : p.offset = 0) {τ : ℝ} (hτ : τ ∈ Ioo 0 u) :
    Banked k g p τ := by
  obtain ⟨A, B, S⟩ := stage_slit h ht0 ht hup
  have ht' : (0 : ℝ) < t := ht0
  have hI : MapsTo (fun s => u * s) (Icc 0 1) (Icc 0 u) := fun s hs =>
    ⟨mul_nonneg hu.le hs.1, mul_le_of_le_one_right hu.le hs.2⟩
  have S' := S.reparam (φ := fun s => φ (u * s) / t) ((hc.comp (by fun_prop) hI).div_const _)
    (fun s hs r hr hsr => (div_lt_div_iff_of_pos_right ht').2 (hm (hI hs) (hI hr) (mul_lt_mul_of_pos_left hsr hu)))
    (by simp [h0]) (by simp only [mul_one, h1]; exact div_self ht'.ne')
  have hγ : ∀ s ∈ Icc (0 : ℝ) 1, arcOf a t (φ (u * s) / t) = p.pos (u * s) := fun s hs => by
    unfold arcOf
    rw [mul_div_cancel₀ _ ht'.ne', hp _ (hI hs)]
  have him : (fun s => p.pos (u * s)) '' Ioc 0 1 = (fun s => arcOf a t (φ (u * s) / t)) '' Ioc 0 1 :=
    (image_congr fun s hs => hγ s (Ioc_subset_Icc_self hs)).symm
  have E := S'.ext
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have S'' : Slit (fun s => p.pos (u * s)) (zipMap a t) (zipArg a t) A B :=
    ⟨⟨E.neg, E.pos, E.cont, by rw [him]; exact E.bij, E.diff, E.inf, E.tip.trans (hγ 1 z1), E.left, E.right, E.low,
      E.high, E.top, E.bot, fun x hx => by rw [him]; exact E.mid x hx, E.injL, E.injR, E.injO⟩, S'.plate, S'.tame,
      S'.cont.congr fun s hs => (hγ s hs).symm, fun s hs r hr hsr => S'.inj hs hr (by
        simp only [hγ s hs, hγ r hr]; exact hsr), (hγ 0 z0).symm.trans S'.zero, fun s hs => by
        rw [← hγ s (Ioc_subset_Icc_self hs)]; exact S'.up s hs⟩
  exact S''.banked hu hτ ha hn fun e c T b => by
    rw [ho, add_zero]; exact bank_reading hw h ht0 ht S'' hR b

end IGBlueprint.Lib.N62_8Fin
