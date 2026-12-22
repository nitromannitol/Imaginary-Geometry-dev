import IGBlueprint.Lib.N28_4FinPath
import IGBlueprint.Lib.CurveMeasBase

/-!
# Node 28.4: common terminal parts

`Mat x y s t`: the two paths agree after the times `s` and `t`, up to an increasing change of time.
`tail_iff`: this is the equality of the terminal parts of the directed curves.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace IGBlueprint.Lib.N28_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N4_3Rep
open IGBlueprint.Lib.N24_5Ray (sig sig_pos sig_lt_one sig_mem sig_strictMono log_sig)
open IGBlueprint.Lib.N24_5 (tailMap)

def Mat (x y : ℝ → ℂ) (s t : ℝ) : Prop := ∃ e : Ici s ≃o Ici t, ∀ r : Ici s, y (e r) = x r

variable {x y v : ℝ → ℂ} {z w : ℂ} {s t u : ℝ}

theorem Mat.symm (h : Mat x y s t) : Mat y x t s := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun r => by rw [← he, e.apply_symm_apply]⟩

theorem Mat.trans (h : Mat x y s t) (h' : Mat y v t u) : Mat x v s u := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨e.trans f, fun r => by rw [OrderIso.trans_apply, hf, he]⟩

theorem Mat.refl (x : ℝ → ℂ) (s : ℝ) : Mat x x s s := ⟨OrderIso.refl _, fun _ => rfl⟩

theorem iso_base (e : Ici s ≃o Ici t) : ((e ⟨s, self_mem_Ici⟩ : Ici t) : ℝ) = t := by
  refine le_antisymm ?_ (e ⟨s, self_mem_Ici⟩).2
  have h : e ⟨s, self_mem_Ici⟩ ≤ e (e.symm ⟨t, self_mem_Ici⟩) :=
    e.monotone (e.symm ⟨t, self_mem_Ici⟩).2
  rw [e.apply_symm_apply] at h
  exact h

theorem Mat.pos (h : Mat x y s t) : x s = y t := by
  obtain ⟨e, he⟩ := h
  rw [← he ⟨s, self_mem_Ici⟩, iso_base]

/-- A match can be started later. -/
theorem Mat.later (h : Mat x y s t) {s' : ℝ} (hs : s ≤ s') : ∃ t', t ≤ t' ∧ Mat x y s' t' ∧
    (s < s' → t < t') := by
  obtain ⟨e, he⟩ := h
  let a : Ici s := ⟨s', hs⟩
  have hq : ∀ q : Ici ((e a : Ici t) : ℝ), (q : ℝ) ∈ Ici t := fun q =>
    mem_Ici.2 (le_trans (mem_Ici.1 (e a).2) (mem_Ici.1 q.2))
  let f : Ici s' ≃o Ici ((e a : Ici t) : ℝ) :=
    { toFun := fun r => ⟨e ⟨r, hs.trans r.2⟩, e.monotone (show a ≤ ⟨r, _⟩ from r.2)⟩
      invFun := fun q => ⟨e.symm ⟨q, hq q⟩, by
        have h1 : e a ≤ e (e.symm ⟨q, hq q⟩) := by
          rw [e.apply_symm_apply]; exact q.2
        exact e.le_iff_le.1 h1⟩
      left_inv := fun r => by simp
      right_inv := fun q => by
        have h2 : ((e (e.symm ⟨(q : ℝ), hq q⟩) : Ici t) : ℝ) = q :=
          congrArg Subtype.val (e.apply_symm_apply ⟨(q : ℝ), hq q⟩)
        exact Subtype.ext h2
      map_rel_iff' := fun {p q} => by
        show e ⟨p, _⟩ ≤ e ⟨q, _⟩ ↔ _
        rw [e.le_iff_le]; rfl }
  refine ⟨_, (e a).2, ⟨f, fun r => he ⟨r, hs.trans r.2⟩⟩, fun hlt => ?_⟩
  have h1 : e ⟨s, self_mem_Ici⟩ < e a := e.lt_iff_lt.2 hlt
  have h2 : ((e ⟨s, self_mem_Ici⟩ : Ici t) : ℝ) < e a := h1
  rwa [iso_base] at h2

/-! ### The dictionary -/

/-- The half-line after `s` in the coordinate of the terminal part. -/
def tk (s : ℝ) (r : Ici s) : Iio (1 : I) :=
  ⟨⟨(sig r - sig s)/(1 - sig s), div_nonneg (sub_nonneg.2 (sig_strictMono.monotone r.2))
      (sub_nonneg.2 (sig_lt_one s).le),
      (div_le_one (sub_pos.2 (sig_lt_one s))).2 (by linarith [sig_lt_one (r : ℝ)])⟩, by
    show (sig r - sig s)/(1 - sig s) < 1
    rw [div_lt_one (sub_pos.2 (sig_lt_one s))]
    linarith [sig_lt_one (r : ℝ)]⟩

theorem tail_tk (s : ℝ) (r : Ici s) : tailMap (sg s) (tk s r) = sg r := by
  apply Subtype.ext
  show sig s + (1 - sig s) * ((sig r - sig s)/(1 - sig s)) = sig r
  rw [mul_div_cancel₀ _ (sub_pos.2 (sig_lt_one s)).ne']; ring

theorem tk_strictMono (s : ℝ) : StrictMono (tk s) := fun p q h => by
  show (sig p - sig s)/(1 - sig s) < (sig q - sig s)/(1 - sig s)
  exact div_lt_div_of_pos_right (sub_lt_sub_right (sig_strictMono h) _) (sub_pos.2 (sig_lt_one s))

theorem tk_surj (s : ℝ) : Function.Surjective (tk s) := by
  intro u
  have hs := sig_lt_one s
  have hp := sig_pos s
  have hu0 : 0 ≤ ((u : I) : ℝ) := (u : I).2.1
  have hu1 : ((u : I) : ℝ) < 1 := u.2
  have h1 : 0 < 1 - sig s := by linarith
  set q := sig s + (1 - sig s) * ((u : I) : ℝ) with hq
  have hq0 : sig s ≤ q := by nlinarith
  have hq1 : q < 1 := by nlinarith
  obtain ⟨r, hr⟩ : ∃ r, sig r = q := ⟨_, sig_log' (hp.trans_le hq0) hq1⟩
  refine ⟨⟨r, sig_strictMono.le_iff_le.1 (hr ▸ hq0)⟩, Subtype.ext (Subtype.ext ?_)⟩
  show (sig r - sig s)/(1 - sig s) = _
  rw [hr, hq, add_sub_cancel_left, mul_div_cancel_left₀ _ h1.ne']

def tkIso (s : ℝ) : Ici s ≃o Iio (1 : I) := (tk_strictMono s).orderIsoOfSurjective _ (tk_surj s)

theorem tkIso_apply (r : Ici s) : tailMap (sg s) (tkIso s r) = sg r := tail_tk s r

/-- Restrict an order isomorphism of the interval. -/
def restr (E : I ≃o I) : Iio (1 : I) ≃o Iio (1 : I) :=
  { toFun := fun u => ⟨E u, by
      have h := E.lt_iff_lt.2 u.2
      rwa [show E (1 : I) = 1 from E.map_top] at h⟩
    invFun := fun u => ⟨E.symm u, by
      have h := E.symm.lt_iff_lt.2 u.2
      rwa [show E.symm (1 : I) = 1 from E.symm.map_top] at h⟩
    left_inv := fun u => by simp
    right_inv := fun u => by simp
    map_rel_iff' := fun {p q} => E.le_iff_le }

/-- Extend an order isomorphism to the end point. -/
theorem exists_extend (f : Iio (1 : I) ≃o Iio (1 : I)) :
    ∃ E : I ≃o I, E 1 = 1 ∧ ∀ u : Iio (1 : I), E u = f u := by
  classical
  let g : I → I := fun u => if h : u < 1 then f ⟨u, h⟩ else 1
  have hg : ∀ u : Iio (1 : I), g u = f u := fun u => dite_eq_left u.2
  have hg1 : g 1 = 1 := dite_eq_right (lt_irrefl _)
  have hm : StrictMono g := by
    intro p q hpq
    have hp : p < 1 := lt_of_lt_of_le hpq (show q ≤ 1 from q.2.2)
    rw [show g p = f ⟨p, hp⟩ from dite_eq_left hp]
    by_cases hq : q < 1
    · rw [show g q = f ⟨q, hq⟩ from dite_eq_left hq]
      exact f.lt_iff_lt.2 (show (⟨p, hp⟩ : Iio (1 : I)) < ⟨q, hq⟩ from hpq)
    · rw [show g q = 1 from dite_eq_right hq]
      exact (f ⟨p, hp⟩).2
  have hs : Function.Surjective g := by
    intro q
    by_cases hq : q < 1
    · exact ⟨f.symm ⟨q, hq⟩, by rw [hg, f.apply_symm_apply]⟩
    · exact ⟨1, by rw [hg1]; exact (le_antisymm (show q ≤ 1 from q.2.2) (not_lt.1 hq)).symm⟩
  refine ⟨hm.orderIsoOfSurjective g hs, ?_, fun u => ?_⟩
  · rw [StrictMono.coe_orderIsoOfSurjective]; exact hg1
  · rw [StrictMono.coe_orderIsoOfSurjective]; exact hg u

theorem raw_tail (h : Ridge x z) (s : ℝ) :
    (crv x z).part (ck h s) 1 = Curve.ofRaw ((rawX h).comp (tailMap (sg s))) := by
  rw [crv_eq h]
  exact (N29_1.raw_tail_eq_part (clock_pos h) (sg s) (ck_mem h s).2).symm

theorem tail_eval (h : Ridge x z) (r : Ici s) :
    ((rawX h).comp (tailMap (sg s))) (tkIso s r) = pt (x r) := by
  rw [ContinuousMap.comp_apply, tkIso_apply, rawX_sg]

theorem tail_one (h : Ridge x z) : ((rawX h).comp (tailMap (sg s))) 1 = pole := by
  have e : tailMap (sg s) 1 = 1 := Subtype.ext (by
    show (sg s : ℝ) + (1 - (sg s : ℝ)) * 1 = 1; ring)
  rw [ContinuousMap.comp_apply, e]
  exact pathX_one

theorem tail_moves (h : Ridge x z) (s : ℝ) (a b : I) (hab : a < b) :
    ∃ u ∈ Icc a b, ((rawX h).comp (tailMap (sg s))) u ≠ ((rawX h).comp (tailMap (sg s))) a := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hc1 : c < 1 := lt_of_lt_of_le hcb (show b ≤ 1 from b.2.2)
  have ha1 : a < 1 := hac.trans hc1
  obtain ⟨p, hp⟩ := (tkIso s).surjective ⟨a, ha1⟩
  obtain ⟨q, hq⟩ := (tkIso s).surjective ⟨c, hc1⟩
  have hpq : p < q := (tkIso s).lt_iff_lt.1 (by rw [hp, hq]; exact hac)
  obtain ⟨r, hr, hne⟩ := h.moves (show (p : ℝ) < q from hpq)
  let r' : Ici s := ⟨r, p.2.trans hr.1⟩
  have h1 : tkIso s p ≤ tkIso s r' := (tkIso s).monotone (show p ≤ r' from hr.1)
  have h2 : tkIso s r' ≤ tkIso s q := (tkIso s).monotone (show r' ≤ q from hr.2)
  rw [hp] at h1
  rw [hq] at h2
  refine ⟨tkIso s r', ⟨h1, le_trans (show ((tkIso s r' : Iio (1:I)) : I) ≤ c from h2) hcb.le⟩, fun he => hne ?_⟩
  have e2 : ((rawX h).comp (tailMap (sg s))) a = pt (x p) := by
    rw [← tail_eval h p, hp]
  rw [tail_eval, e2] at he
  exact OnePoint.coe_injective he

theorem tail_iff (hx : Ridge x z) (hy : Ridge y w) (s t : ℝ) :
    (crv x z).part (ck hx s) 1 = (crv y w).part (ck hy t) 1 ↔ Mat x y s t := by
  rw [raw_tail, raw_tail]
  constructor
  · intro he
    obtain ⟨E, hE, hE', hE0, hE1, h1⟩ := N30_1RawClock.exists_raw_clock (tail_moves hx s)
    obtain ⟨F, hF, hF', hF0, hF1, h2⟩ := N30_1RawClock.exists_raw_clock (tail_moves hy t)
    let G : I ≃o I := StrictMono.orderIsoOfSurjective (F.symm ∘ E) (hF'.comp hE)
      (F.symm.surjective.comp E.surjective)
    have hG : ∀ u, ((rawX hy).comp (tailMap (sg t))) (G u) = ((rawX hx).comp (tailMap (sg s))) u := by
      intro u
      rw [← h1 u, he, ← h2]
      show Curve.run _ (F (F.symm (E u)) : I) = _
      rw [F.apply_symm_apply]
    refine ⟨((tkIso s).trans (restr G)).trans (tkIso t).symm, fun r => ?_⟩
    set q := (((tkIso s).trans (restr G)).trans (tkIso t).symm) r with hq
    have e1 : tkIso t q = restr G (tkIso s r) := by
      rw [hq, OrderIso.trans_apply, OrderIso.trans_apply, OrderIso.apply_symm_apply]
    have e2 := tail_eval hy q
    rw [e1] at e2
    have e3 := hG (tkIso s r)
    rw [tail_eval hx r] at e3
    exact OnePoint.coe_injective (e2.symm.trans e3)
  · rintro ⟨e, he⟩
    obtain ⟨E, hE1, hE⟩ := exists_extend (((tkIso s).symm.trans e).trans (tkIso t))
    refine Quot.sound (N1_2.matchCost_eq_zero_of E fun u => ?_)
    by_cases hu : u < 1
    · obtain ⟨r, hr⟩ := (tkIso s).surjective ⟨u, hu⟩
      have e1 : E u = tkIso t (e r) := by
        have h3 := hE ⟨u, hu⟩
        rw [← hr, OrderIso.trans_apply, OrderIso.trans_apply, OrderIso.symm_apply_apply] at h3
        rw [← h3, hr]
      have e2 : u = (tkIso s r : I) := by rw [hr]
      rw [e1, tail_eval hy, he]
      conv_lhs => rw [e2]
      exact tail_eval hx r
    · have hu1 : u = 1 := le_antisymm (show u ≤ 1 from u.2.2) (not_lt.1 hu)
      rw [hu1, hE1, tail_one, tail_one]

/-- The tail pairs of the two directed curves. -/
theorem mem_tailPairs (hx : Ridge x z) (hy : Ridge y w) {p : ℝ × ℝ} :
    p ∈ (crv x z).tailPairs (crv y w) ↔ ∃ s t, Mat x y s t ∧ p = (ck hx s, ck hy t) := by
  constructor
  · rintro ⟨h1, h2, h⟩
    obtain ⟨s, hs⟩ := exists_ck hx h1
    obtain ⟨t, ht⟩ := exists_ck hy h2
    refine ⟨s, t, (tail_iff hx hy s t).1 (by rw [hs, ht]; exact h), Prod.ext hs.symm ht.symm⟩
  · rintro ⟨s, t, h, rfl⟩
    exact ⟨ck_mem hx s, ck_mem hy t, (tail_iff hx hy s t).2 h⟩

end IGBlueprint.Lib.N28_4Fin
