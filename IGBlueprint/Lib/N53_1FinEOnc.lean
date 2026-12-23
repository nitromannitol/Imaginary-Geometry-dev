import IGBlueprint.Lib.N53_1FinLft
import IGBlueprint.Lib.N48_5FinAsm
import IGBlueprint.Lib.N36_2FinFubRul

/-!
# Node 53.1, `FillStep`: a label in a cell is visited once

`once_pair`: the paired filling visits a prescribed point once. `Thick`: in each interval of time there is a time of a point which is visited only once.
`once_cells`: a label of the plane is visited once by the filling of its cell, in whichever cell it is.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N36_2Fin (Once dl dk scaled_dl)
open IGBlueprint.Lib.N48_1Fin (pairG)
open IGBlueprint.Lib.N48_3Fin (Fill JJ to_pair pair_run)
open IGBlueprint.Lib.N42_4Fin (Gd ae_gd ae_walls aem_walls aem_sector lens_back)
open IGBlueprint.Lib.N40_4Fin (walls sector_shift)

local notation "I" => unitInterval

variable {K : ℝ} {G : HGraph} {p : Seed} {A : Curve}

/-- In each interval of time there is a time of a point which is visited only once. -/
def Thick (A : Curve) : Prop := ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ w ∈ H, ∃ t ∈ Ioo a b, A.times (pt w) = {t}

theorem exch_H {w : ℂ} (hw : w ∈ H) : -w⁻¹ ∈ H ∧ exchange (pt w) = pt (-w⁻¹) := by
  have h0 : 0 < w.im := hw
  have h1 : w ≠ 0 := by rintro rfl; exact lt_irrefl _ h0
  refine ⟨?_, N6_3.exchange_pt h1⟩
  show 0 < (-w⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos h0 (Complex.normSq_pos.2 h1)

theorem times_pair {g : HField} (e : I ≃o I) (he : ∀ t : I, (pairG K G g).run (e t) = exchange ((G (reverseSigned K g)).run (1 - t)))
    {w : ℂ} (hw : w ∈ H) {t : I} (h : (G (reverseSigned K g)).times (pt (-w⁻¹)) = {1 - (t:ℝ)}) : (pairG K G g).times (pt w) = {(e t : ℝ)} := by
  obtain ⟨-, h1⟩ := exch_H hw
  have h0 : (G (reverseSigned K g)).run (1 - t) = pt (-w⁻¹) := (h.symm ▸ mem_singleton (1 - (t:ℝ)) : (1 - (t:ℝ)) ∈ (G (reverseSigned K g)).times (pt (-w⁻¹))).2
  refine Subset.antisymm (fun r hr => ?_) (singleton_subset_iff.2 ⟨(e t).2, ?_⟩)
  · obtain ⟨q, hq⟩ := e.surjective ⟨r, hr.1⟩
    have h2 := he q
    rw [hq] at h2
    have h3 : (G (reverseSigned K g)).run (1 - q) = pt (-w⁻¹) := by
      rw [← h1, ← hr.2, show (pairG K G g).run r = _ from h2, N3_2.exchange_exchange]
    have h4 : (1 - (q:ℝ)) ∈ (G (reverseSigned K g)).times (pt (-w⁻¹)) := ⟨⟨by linarith [q.2.2], by linarith [q.2.1]⟩, h3⟩
    rw [h, mem_singleton_iff] at h4
    have h5 : q = t := Subtype.ext (by linarith)
    rw [h5] at hq
    exact (congrArg Subtype.val hq).symm
  · rw [he, h0, ← h1, N3_2.exchange_exchange]

/-- **A prescribed point is visited once by the paired filling.** -/
theorem once_pair (hK : narrow K) (hG : Fill K G) {w : ℂ} (hw : w ∈ H) : ∀ᵐ g ∂JJ K, Once (pairG K G g) w := by
  obtain ⟨z, hz, i, -, hi, -⟩ := N48_5Fin.list_two (exch_H hw).1 (exch_H hw).1
  filter_upwards [to_pair hK hG.shape, to_pair hK (hG.dense z hz)] with g h1 h2
  obtain ⟨e, he⟩ := pair_run h1
  have h3 : Once (G (reverseSigned K g)) (-w⁻¹) := hi ▸ h2.1 i
  have h4 := N36_2Fin.times_of_once h3
  obtain ⟨h5, -⟩ := N36_2Fin.first_mem h3
  exact N36_2Fin.once_of_times (times_pair e he hw (t := ⟨1 - _, ⟨by linarith [h5.2], by linarith [h5.1]⟩⟩) (by rw [h4]; simp))

/-- **The paired filling is thick.** -/
theorem thick_pair (hK : narrow K) (hG : Fill K G) : ∀ᵐ g ∂JJ K, Thick (pairG K G g) := by
  obtain ⟨z, hz⟩ := N48_1Fin.exists_inHalf
  filter_upwards [to_pair hK hG.shape, to_pair hK (hG.dense z hz)] with g h1 h2 a b ha hab hb
  obtain ⟨e, he⟩ := pair_run h1
  have haI : a ∈ I := ⟨ha, hab.le.trans hb⟩
  have hbI : b ∈ I := ⟨ha.trans hab.le, hb⟩
  have h3 : e.symm ⟨a, haI⟩ < e.symm ⟨b, hbI⟩ := e.symm.strictMono hab
  set s := e.symm ⟨a, haI⟩
  set u := e.symm ⟨b, hbI⟩
  have h3' : (s:ℝ) < u := h3
  have hm : (1 - ((s:ℝ) + u)/2) ∈ I := ⟨by linarith [s.2.2, u.2.2], by linarith [s.2.1, u.2.1]⟩
  obtain ⟨_, h4, i, rfl⟩ := mem_closure_iff_nhds.1 (h2.2 hm) (Ioo (1 - (u:ℝ)) (1 - s)) (Ioo_mem_nhds (by linarith) (by linarith))
  have h6 := N36_2Fin.times_of_once (h2.1 i)
  have hv : z i ∈ H := hz.1.1 ⟨i, rfl⟩
  set τ := (G (reverseSigned K g)).firstTime {pt (z i)}
  have h7 : -(-(z i)⁻¹)⁻¹ = z i := by rw [inv_neg, inv_inv, neg_neg]
  let t : I := ⟨1 - τ, by linarith [h4.2, s.2.1], by linarith [h4.1, u.2.2]⟩
  refine ⟨_, (exch_H hv).1, e t, ⟨?_, ?_⟩, times_pair e he (exch_H hv).1 (t := t) (by rw [h7, h6]; simp [t])⟩
  · have : s < t := Subtype.mk_lt_mk.2 (show (s:ℝ) < 1 - τ by linarith [h4.2])
    have := e.strictMono this
    rw [show e s = ⟨a, haI⟩ from e.apply_symm_apply _] at this
    exact this
  · have : t < u := Subtype.mk_lt_mk.2 (show 1 - τ < (u:ℝ) by linarith [h4.1])
    have := e.strictMono this
    rw [show e u = ⟨b, hbI⟩ from e.apply_symm_apply _] at this
    exact this

/-- **The filling of a cell visits a label of the plane once**, in the section of the lower wall. -/
theorem once_low (hK : narrow K) (hG : Fill K G) (hp : p.sector K) (v : ℂ) : ∀ᵐ x ∂wpField p.r, ∀ l : Lens,
    l.occupied p (walls p x) → l.scaled → ∀ w ∈ H, Complex.exp (l.liftMap w) = v →
      Once (pairG K G (sgn K (l.field p 0 (sectorField p x)))) (-w⁻¹) := by
  obtain ⟨J, hJ, hR⟩ := N40_4Fin.fieldStep K p hp
  have hB : MeasurableSet {q : (ℂ × ℂ) × HField × Unit | Complex.exp q.1.2 = v ∧ ¬ Once (pairG K G (sgn K q.2.1)) (-(q.1.1)⁻¹)} := by
    refine (measurableSet_eq_fun (Complex.measurable_exp.comp (measurable_snd.comp measurable_fst)) measurable_const).inter ?_
    have h1 : Measurable fun q : (ℂ × ℂ) × HField × Unit => (pairG K G (sgn K q.2.1), -(q.1.1)⁻¹) :=
      (((N48_1Fin.meas_pairG hG.meas).comp (meas_sgn K)).comp (measurable_fst.comp measurable_snd)).prodMk (measurable_fst.comp measurable_fst).inv.neg
    exact (h1 N36_2Fin.Fub.meas_once).compl
  have h1 := lens_back hp hJ (T := Unit) (z := fun _ => ()) aemeasurable_const hB (by
    filter_upwards [hR, ae_gd hp] with d hd hg l hl _
    obtain ⟨h2, h3⟩ := hd.2 l hl
    by_cases hw : ∃ w ∈ H, Complex.exp (l.liftMap w) = v
    · obtain ⟨w, hw, e⟩ := hw
      have h4 : ∀ᵐ f ∂(gapHeights p.q).law, Once (pairG K G (sgn K f)) (-w⁻¹) := by
        rw [hp.2.1]
        have h2 : ∀ᵐ g ∂(gapHeights (dual K)).law.map (sgn K), Once (pairG K G g) (-w⁻¹) := by
          rw [law_signed hK]; exact once_pair hK hG (exch_H hw).1
        exact ae_of_ae_map (meas_sgn K).aemeasurable h2
      rw [← h3] at h4
      filter_upwards [ae_of_ae_map h2 h4] with y hy w' hw' h5
      have h6 : w' = w := (N40_4Fin.project_conf hl.1 hg.inj).2.1 hw' hw (h5.1.trans e.symm)
      exact h5.2 (h6 ▸ hy)
    · exact ae_of_all _ fun y w hw' h5 => hw ⟨w, hw', h5.1⟩)
  filter_upwards [h1] with x hx l hl hs w hw e
  by_contra hn
  exact hx l hl hs w hw ⟨e, hn⟩

/-- **The filling of a cell visits a label of the plane once**, in the section of the representative. -/
theorem once_cells (H1 : Inp K G) (hp : p.sector K) (v : ℂ) : ∀ᵐ x ∂wpField p.r, ∀ l : Lens,
    l.occupied p (sectorWalls p x.rep) → l.scaled → ∀ w ∈ H, Complex.exp (l.liftMap w) = v → Once (cel K G p x.rep l) (-w⁻¹) := by
  filter_upwards [N48_6Fin.realStep K p H1.narrow hp, once_low H1.narrow H1.fill hp v] with x a1 a2 l hl hs w hw e
  obtain ⟨m, hm⟩ := sector_shift p x
  obtain ⟨c1, c2⟩ := a1.shf m
  have h3 : (dl l m).occupied p (walls p x) := by
    show (dl l m).occupied p (sectorWalls p (sectorField p x)); rw [hm]; exact occ_shf a1.shape c1 c2 hl
  have hok : N29_7Fin.LiftOK l := (N29_7Fin.exists_walls (line_iff.1 a1.shape.1).2 (line_iff.1 a1.shape.2.1).2 hl.1.1 hl.1.2.2).1
  have h4 := a2 _ h3 (scaled_dl.2 hs) w hw (by rw [N36_2Fin.liftMap_dl hok (N36_2Fin.H_sub hw), exp_deck']; exact e)
  have h5 : pairG K G (sgn K ((dl l m).field p 0 (sectorField p x))) = cel K G p (sectorField p x) (dl l m) := by
    unfold cel Lens.signedGap sgn; rw [hp.2.1]
  rw [h5, hm, cel_shf a1.shape hl m] at h4
  exact h4

/-- **The fillings of all cells are thick.** -/
theorem thick_cells (H1 : Inp K G) (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, ∀ l : Lens,
    l.occupied p (sectorWalls p x.rep) → l.scaled → Thick (cel K G p x.rep l) := by
  filter_upwards [cells_ae H1.narrow hp (thick_pair H1.narrow H1.fill)] with x a l hl hs
  have h2 := a 0 l (by rwa [Int.cast_zero, zero_mul, N25_2Pin.shift_zero]) hs
  rwa [Int.cast_zero, zero_mul, N25_2Pin.shift_zero] at h2

end IGBlueprint.Lib.N53_1Fin
