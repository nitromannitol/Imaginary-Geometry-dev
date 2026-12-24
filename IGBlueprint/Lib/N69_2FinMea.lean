import IGBlueprint.Lib.N69_2FinCop
import IGBlueprint.Lib.N62_7FinMeaA

/-!
# Node 69.2: the data and the field of a copy are measurable

`rnd_stp`: on the event that the landing index is `m`, the data of the copy `i` are random steps. `meas_ofU`: the field of a copy is a jointly measurable function
of the field of the slit and of the two ports. **`copy_meas`**: the word of the data and the field of a copy are measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Rnd Vers Slit)

/-! ### The ports for a fixed index -/

/-- The port of the source, from the two corners and the seam. -/
def srcR (m : ℤ) (i : ℕ) (l r p : ℝ) : ℝ := if i = 0 then p else if m < 0 then r else l
/-- The gap. -/
def gapR (m : ℤ) (i : ℕ) (l r p : ℝ) : ℝ := (if m < 0 then l else r) - srcR m i l r p

theorem srcV_R {a : Arrival} {i : ℕ} {m : ℤ} (hm : a.index = m) : srcV a i = srcR m i (a.port .left) (a.port .right) a.seam := by
  subst hm; unfold srcV srcR; split_ifs <;> rfl

theorem gapV_R {a : Arrival} {i : ℕ} {m : ℤ} (hm : a.index = m) : gapV a i = gapR m i (a.port .left) (a.port .right) a.seam := by
  unfold gapV gapR; rw [srcV_R hm]; subst hm; unfold clsV; split_ifs <;> rfl

variable {Ω : Type} [MeasurableSpace Ω]

theorem meas_srcR (m : ℤ) (i : ℕ) {l r p : Ω → ℝ} (hl : Measurable l) (hr : Measurable r) (hp : Measurable p) :
    Measurable fun ω => srcR m i (l ω) (r ω) (p ω) := by unfold srcR; split_ifs <;> assumption

theorem meas_gapR (m : ℤ) (i : ℕ) {l r p : Ω → ℝ} (hl : Measurable l) (hr : Measurable r) (hp : Measurable p) :
    Measurable fun ω => gapR m i (l ω) (r ω) (p ω) := by
  unfold gapR; refine Measurable.sub ?_ (meas_srcR m i hl hr hp); split_ifs <;> assumption

/-! ### The data -/

/-- The image of a real point, for all points. -/
theorem Rm_re (a : Arrival) (i : ℕ) (x : ℝ) : (value (Rm a i (realPt x))).re =
    if i = a.index.natAbs then x + srcV a i else if x = -gapV a i then 0 else gapV a i * x / (gapV a i + x) + srcV a i := by
  by_cases h : fin a i x
  · rw [Rm_real h]
    show ((imR a i x : ℝ) : ℂ).re = _
    rw [Complex.ofReal_re]; unfold imR
    by_cases hi : i = a.index.natAbs
    · simp only [ite_eq_left hi]
    · simp only [ite_eq_right hi, ite_eq_right (h.resolve_left hi)]
  · rw [Rm_real_pole h]
    unfold fin at h
    push Not at h
    simp only [ite_eq_right h.1, ite_eq_left h.2]
    simp [value, pole]

/-- **The data of a copy are random steps.** -/
theorem rnd_stp {A : Ω → Arrival} {E : Set Ω} {m : ℤ} {c θ : ℝ} {s e : Ω → ℝ} (h : Rnd E fun ω => (A ω).slitData) (hs : Measurable s) (he : Measurable e)
    (hm : ∀ ω ∈ E, (A ω).index = m) (i : ℕ) (hse : ∀ ω ∈ E, srcV (A ω) i = s ω) (hge : ∀ ω ∈ E, gapV (A ω) i = e ω)
    (hk : ∀ ω, (A ω).k = c) (hθ : ∀ ω, (A ω).θ = θ) (hv : ∀ ω ∈ E, (stp (A ω) i).valid) : Rnd E fun ω => stp (A ω) i := by
  obtain ⟨-, ⟨f, hf, hfe⟩, ⟨p, q, hp, hq, hpq⟩⟩ := h
  have hs' : Measurable fun x : Ω × ℝ => s x.1 := hs.comp measurable_fst
  have he' : Measurable fun x : Ω × ℝ => e x.1 := he.comp measurable_fst
  refine ⟨hv, ⟨fun x => f (x.1, if i = m.natAbs then x.2 + s x.1 else if x.2 = -e x.1 then 0 else e x.1 * x.2 / (e x.1 + x.2) + s x.1) -
      chi c * ((if i = m.natAbs then 0 else targetArgument (e x.1) (x.2 : ℂ)) + fullTurn * (if m < 0 then m + i else m - i : ℤ)) - θ * chi c, ?_, fun ω hω t => ?_⟩,
    ⟨fun j => match j with
        | 0 => fun _ => 0
        | 1 => fun ω => -e ω
        | j+2 => fun ω => if i = m.natAbs then p j ω - s ω else e ω * (p j ω - s ω) / (e ω - (p j ω - s ω)),
      fun j => match j with
        | 0 => univ
        | 1 => univ
        | j+2 => q j, fun j => ?_, fun j => ?_, fun ω hω y => ?_⟩⟩
  · refine ((hf.comp (measurable_fst.prodMk ?_)).sub (((Measurable.add ?_ measurable_const)).const_mul _)).sub_const _
    · split_ifs
      · exact measurable_snd.add hs'
      · exact Measurable.ite (measurableSet_eq_fun measurable_snd he'.neg) measurable_const
          (((he'.mul measurable_snd).div (he'.add measurable_snd)).add hs')
    · split_ifs
      · exact measurable_const
      · unfold targetArgument
        refine Measurable.const_mul (Measurable.sub ?_ ?_) _
        · exact Complex.measurable_arg.comp ((Complex.continuous_ofReal.measurable.comp measurable_snd).add (Complex.continuous_ofReal.measurable.comp he'))
        · exact Measurable.ite (measurableSet_lt he' measurable_const) measurable_const measurable_const
  · show (A ω).slitData.value (value (Rm (A ω) i (realPt t))).re - chi (A ω).k * alp (A ω) i t - (A ω).θ * chi (A ω).k = _
    rw [Rm_re, hfe ω hω, hk, hθ, hse ω hω, hge ω hω]
    unfold alp turnV
    rw [hm ω hω, hge ω hω]
  · match j with
    | 0 => exact measurable_const
    | 1 => exact he.neg
    | j+2 =>
      show Measurable fun ω => if i = m.natAbs then p j ω - s ω else e ω * (p j ω - s ω) / (e ω - (p j ω - s ω))
      split_ifs
      · exact (hp j).sub hs
      · exact (he.mul ((hp j).sub hs)).div (he.sub ((hp j).sub hs))
  · match j with
    | 0 => exact MeasurableSet.univ
    | 1 => exact MeasurableSet.univ
    | j+2 => exact hq j
  · show y ∈ insert 0 (insert (-gapV (A ω) i) ((A ω).slitData.changes.image fun y =>
      if i = (A ω).index.natAbs then y - srcV (A ω) i else gapV (A ω) i * (y - srcV (A ω) i) / (gapV (A ω) i - (y - srcV (A ω) i)))) ↔ _
    rw [hse ω hω, hge ω hω, hm ω hω]
    simp only [Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (rfl | rfl | ⟨x, hx, rfl⟩)
      · exact ⟨0, trivial, rfl⟩
      · exact ⟨1, trivial, rfl⟩
      · obtain ⟨j, h1, rfl⟩ := (hpq ω hω x).1 hx
        exact ⟨j+2, h1, rfl⟩
    · rintro ⟨j, h1, h2⟩
      match j, h1, h2 with
      | 0, _, h2 => exact .inl h2.symm
      | 1, _, h2 => exact .inr (.inl h2.symm)
      | j+2, h1, h2 => exact .inr (.inr ⟨_, (hpq ω hω _).2 ⟨j, h1, rfl⟩, h2⟩)

/-! ### The field -/

/-- **The field of a copy is measurable in the field of the slit and the ports.** -/
theorem meas_out (k : ℝ) (b : Prop) [Decidable b] (t : ℝ) : ∃ T : HField × (ℝ × ℝ) → HField, Measurable T ∧ ∀ f, ∀ e s : ℝ, e ≠ 0 →
    T (f, (e, s)) = pullAdd hWin (fun z => (if b then z else (e : ℂ) * z / ((e : ℂ) + z)) + (s : ℂ))
      (fun z => -chi k * ((if b then 0 else targetArgument e z) + t)) f := by
  let ε : ℝ × ℝ → ℝ := fun p => if p.1 = 0 then 1 else p.1
  have hε : ∀ p, ε p ≠ 0 := fun p => by show (if p.1 = 0 then 1 else p.1) ≠ 0; split_ifs with h; exacts [one_ne_zero, h]
  have hεm : Measurable ε := Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const measurable_fst
  have hεc : Measurable fun p => ((ε p : ℝ) : ℂ) := Complex.continuous_ofReal.measurable.comp hεm
  have hC : ∀ p : ℝ × ℝ, N42_1Fin.Conf fun z : ℂ => (if b then z else (ε p : ℂ) * z / ((ε p : ℂ) + z)) + (p.2 : ℂ) := fun p => by
    refine Conf_comp (f := fun z : ℂ => z + (p.2 : ℂ)) (N42_1Fin.conf_shift p.2) (g := fun z => if b then z else (ε p : ℂ) * z / ((ε p : ℂ) + z)) ?_
    split_ifs
    · exact ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩
    · have h1 := (N62_5Fin.conf_coord (hε p)).1
      have h2 : EqOn (fun z : ℂ => (ε p : ℂ) * z / ((ε p : ℂ) + z)) (localCoord (targetMap (ε p))) H := fun z hz => (N33_1FinBd.coord_target hz).symm
      exact ⟨h1.hol.congr h2, h1.inj.congr h2.symm, h1.maps.congr h2.symm⟩
  refine ⟨fun p => pullAdd hWin (fun z => (if b then z else (ε p.2 : ℂ) * z / ((ε p.2 : ℂ) + z)) + (p.2.2 : ℂ))
      (fun z => -chi k * ((if b then 0 else targetArgument (ε p.2) z) + t)) p.1, ?_, fun f e s he => ?_⟩
  · refine N29_2.measurable_pullAdd_chartFamily (Ω := ℝ × ℝ) (U := hWin) (V := hWin)
      (fun p z => (if b then z else (ε p : ℂ) * z / ((ε p : ℂ) + z)) + (p.2 : ℂ)) (fun p z => -chi k * ((if b then 0 else targetArgument (ε p) z) + t))
      (fun p => (hC p).hol) (fun p => (hC p).inj) (fun p => (hC p).maps) (fun z hz => ?_) (fun p => ?_) (fun z hz => ?_)
    · refine Measurable.add ?_ (Complex.continuous_ofReal.measurable.comp measurable_snd)
      split_ifs
      · exact measurable_const
      · exact (hεc.mul_const _).div (hεc.add_const _)
    · refine continuousOn_const.mul (ContinuousOn.add ?_ continuousOn_const)
      split_ifs
      · exact continuousOn_const
      · exact N33_1FinBd.cont_targetArgument
    · refine Measurable.const_mul (Measurable.add_const ?_ _) _
      split_ifs
      · exact measurable_const
      · unfold targetArgument
        refine Measurable.const_mul (Measurable.sub ?_ ?_) _
        · exact Complex.measurable_arg.comp (measurable_const.add hεc)
        · exact Measurable.ite (measurableSet_lt hεm measurable_const) measurable_const measurable_const
  · have h1 : ε (e, s) = e := ite_eq_right he
    show pullAdd hWin (fun z => (if b then z else (ε (e, s) : ℂ) * z / ((ε (e, s) : ℂ) + z)) + (s : ℂ))
      (fun z => -chi k * ((if b then 0 else targetArgument (ε (e, s)) z) + t)) f = _
    rw [h1]

theorem outU_eq {a : Arrival} {i : ℕ} (hg : gapV a i ≠ 0) (f : HField) : outU a i f =
    pullAdd hWin (fun z => (if i = a.index.natAbs then z else (gapV a i : ℂ) * z / ((gapV a i : ℂ) + z)) + (srcV a i : ℂ))
      (fun z => -chi a.k * ((if i = a.index.natAbs then 0 else targetArgument (gapV a i) z) + fullTurn * turnV a i)) f := by
  refine N42_1Fin.pullAdd_congr (fun z hz => ?_) (fun z _ => rfl) f
  rw [Rm_coord hg hz, N33_1FinBd.coord_target hz]

/-! ### Both together -/

/-- **The word and the field of a copy are measurable.** -/
theorem copy_meas {k θ : ℝ} {b : Steps} {z : ℂ} {P : Measure HField} {h : HField → HField} (hb : b.valid)
    (hrec : AEMeasurable (fun g => (⟨k,θ,b,z,h g⟩ : Arrival).record) P) (hunz : AEMeasurable (fun g => (⟨k,θ,b,z,h g⟩ : Arrival).unzipped) P)
    (hS : ∀ᵐ g ∂P, let a : Arrival := ⟨k,θ,b,z,h g⟩
      Slit a.stem a.z a.x a.port a.seam) (i : ℤ → ℕ) (k' : ℝ) :
    AEMeasurable (fun g => (stp ⟨k,θ,b,z,h g⟩ (i (⟨k,θ,b,z,h g⟩ : Arrival).index)).word k' 0 0) P ∧
      AEMeasurable (fun g => ofV ⟨k,θ,b,z,h g⟩ (i (⟨k,θ,b,z,h g⟩ : Arrival).index)) P := by
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hne : Nonempty HField := ⟨0⟩
  let A : HField → Arrival := fun g => ⟨k,θ,b,z,h g⟩
  obtain ⟨G, hG, hGm, hGs⟩ := ((hS.and hrec.ae_eq_mk).and hunz.ae_eq_mk).exists_measurable_mem
  have hrcm : Measurable (hrec.mk _) := hrec.measurable_mk
  have hS' : ∀ g ∈ G, Slit (A g).stem (A g).z (A g).x (A g).port (A g).seam ∧ (A g).stem = (hrec.mk _ g).1 ∧
      (A g).index = (hrec.mk _ g).2.1 ∧ (A g).seam = (hrec.mk _ g).2.2 := fun g hg => by
    obtain ⟨⟨h1, h2⟩, -⟩ := hGs g hg
    have h2 : (A g).record = hrec.mk _ g := h2
    exact ⟨h1, congrArg Prod.fst h2, congrArg (fun y => y.2.1) h2, congrArg (fun y => y.2.2) h2⟩
  have hp := (measurable_snd.comp measurable_snd).comp hrcm
  have hn := (measurable_fst.comp measurable_snd).comp hrcm
  obtain ⟨l, r, hl, hr, hlr, hR⟩ := N62_7Fin.rnd_slit (h := h) hb hGm (measurable_fst.comp hrcm) hp hS'
  have hU : ∀ g ∈ G, (A g).unzipped = hunz.mk _ g := fun g hg => (hGs g hg).2
  set n : HField → ℤ := fun g => (hrec.mk _ g).2.1 with hnd
  set p : HField → ℝ := fun g => (hrec.mk _ g).2.2 with hpd
  have hsr : ∀ m, ∀ g ∈ G ∩ n ⁻¹' {m}, srcV (A g) (i m) = srcR m (i m) (l g) (r g) (p g) := fun m g hg => by
    rw [srcV_R ((hS' g hg.1).2.2.1.trans hg.2), (hlr g hg.1).1, (hlr g hg.1).2, (hS' g hg.1).2.2.2]
  have hgr : ∀ m, ∀ g ∈ G ∩ n ⁻¹' {m}, gapV (A g) (i m) = gapR m (i m) (l g) (r g) (p g) := fun m g hg => by
    rw [gapV_R ((hS' g hg.1).2.2.1.trans hg.2), (hlr g hg.1).1, (hlr g hg.1).2, (hS' g hg.1).2.2.2]
  have hge : ∀ g ∈ G, ∀ j, gapV (A g) j ≠ 0 := fun g hg j => gap_ne (hS' g hg).1.mid
  have hR' : ∀ m : ℤ, Rnd (G ∩ n ⁻¹' {m}) fun g => stp (A g) (i m) := fun m =>
    rnd_stp (hR m) (meas_srcR m (i m) hl hr hp) (meas_gapR m (i m) hl hr hp) (fun g hg => (hS' g hg.1).2.2.1.trans hg.2) (i m) (hsr m) (hgr m)
      (fun _ => rfl) (fun _ => rfl) fun g hg => stp_valid (hS' g hg.1).1 hb (hge g hg.1 _)
  constructor
  · choose W hWm hWe using fun m => (hR' m).word (hGm.inter (hn (measurableSet_singleton m))) k'
    refine ⟨fun g => W (n g) g, N62_7Fin.glue hn hWm, ?_⟩
    filter_upwards [hG] with g hg
    rw [show (⟨k,θ,b,z,h g⟩ : Arrival).index = n g from (hS' g hg).2.2.1]
    exact hWe _ g ⟨hg, rfl⟩
  · choose T hTm hTe using fun m : ℤ => meas_out k (i m = m.natAbs) (fullTurn * (if m < 0 then m + i m else m - i m : ℤ))
    refine ⟨fun g => shift (T (n g) (hunz.mk _ g, (gapR (n g) (i (n g)) (l g) (r g) (p g), srcR (n g) (i (n g)) (l g) (r g) (p g)))) (-(θ * chi k)),
      (ExtMillerWu.meas_shift _).comp (N62_7Fin.glue (W := fun m g => T m (hunz.mk _ g, (gapR m (i m) (l g) (r g) (p g), srcR m (i m) (l g) (r g) (p g)))) hn
        fun m => (hTm m).comp (hunz.measurable_mk.prodMk ((meas_gapR m (i m) hl hr hp).prodMk (meas_srcR m (i m) hl hr hp)))), ?_⟩
    filter_upwards [hG] with g hg
    have hm : (A g).index = n g := (hS' g hg).2.2.1
    have hg' : g ∈ G ∩ n ⁻¹' {n g} := ⟨hg, rfl⟩
    have h1 := hge g hg (i (n g))
    show shift (outU (A g) (i (A g).index) (A g).unzipped) (-(θ * chi k)) = _
    rw [hm, outU_eq h1, ← hgr _ g hg', ← hsr _ g hg', hTe _ _ _ _ h1, hU g hg]
    unfold turnV
    rw [hm]

end IGBlueprint.Lib.N69_2Fin
