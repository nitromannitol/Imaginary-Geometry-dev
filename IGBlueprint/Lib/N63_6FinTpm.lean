import IGBlueprint.Lib.N63_6FinTpl
import IGBlueprint.Lib.N63_6FinStp
import IGBlueprint.Lib.N7_4FinY2

/-!
# Node 63.6: two matching landings in common charts

`Mch`: two landed stems with their common charts, seen from one side of the window. `Mch.seam`: the seams correspond, if the seam of the
first landing is unique.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (Hc hf ext)
open IGBlueprint.Lib.N62_7Fin (Slit)

/-- **Two landed stems in common charts**, seen from the side `ω` of the window. -/
structure Mch (E E' : SharedEnd) (O : Region) (a b : Arrival) (G G' : ℂ → ℂ) (ω : Side) (φ θ h θ' t : ℂ → ℂ) (ρ : ℝ) : Prop where
  cmp : Comp E E' O a b
  slit : Slit a.stem a.z a.x a.port a.seam
  slit' : Slit b.stem b.z b.x b.port b.seam
  win : Win E G
  win' : Win E' G'
  inn : a.stem.trace ⊆ E.room O
  inn' : b.stem.trace ⊆ E'.room O
  same : E.stop O a.stem = E'.stop O b.stem
  rad : ∀ v : ℂ, pt v ∈ O → 0 ≤ v.im → v ∈ hd ρ
  chs : Chs (gw ω G) (gw ω G') (fs a.stem (tw ω E.ori) (a.port (tw ω E.ori))) (fs b.stem (tw ω E'.ori) (b.port (tw ω E'.ori)))
    (sg (tw ω E.ori) '' ext a.stem) (sg (tw ω E'.ori) '' ext b.stem) a.width b.width ρ φ h t
  sym : Sym φ θ
  sym' : Sym h θ'

theorem port_l (a : Arrival) : a.port .left = a.corners.1 := rfl
theorem port_r (a : Arrival) : a.port .right = a.corners.2 := rfl

theorem uIoo_aff (s : Side) (P x y v : ℝ) : P + s.sign * v ∈ uIoo (P + s.sign * x) (P + s.sign * y) ↔ v ∈ uIoo x y := by
  simp only [uIoo, mem_Ioo, lt_sup_iff, inf_lt_iff]
  cases s
  · simp only [Side.sign]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩ <;> constructor <;> first | (left; linarith) | (right; linarith)
    · rintro ⟨h1 | h1, h2 | h2⟩ <;> constructor <;> first | (left; linarith) | (right; linarith)
  · simp only [Side.sign]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩ <;> constructor <;> first | (left; linarith) | (right; linarith)
    · rintro ⟨h1 | h1, h2 | h2⟩ <;> constructor <;> first | (left; linarith) | (right; linarith)

theorem uIoo_par {n : ℝ → ℝ} {x y : ℝ} (hn : StrictMonoOn n (uIcc x y)) (hc : ContinuousOn n (uIcc x y)) (v : ℝ) :
    v ∈ uIoo (n x) (n y) ↔ ∃ u ∈ uIoo x y, n u = v := by
  have hx : x ∈ uIcc x y := left_mem_uIcc
  have hy : y ∈ uIcc x y := right_mem_uIcc
  rcases lt_trichotomy x y with h | h | h
  · have h1 := hn hx hy h
    rw [uIoo_of_lt h, uIoo_of_lt h1]
    rw [uIcc_of_lt h] at hn hc
    refine ⟨fun hv => ?_, ?_⟩
    · obtain ⟨u, hu, e⟩ := intermediate_value_Ioo h.le hc hv; exact ⟨u, hu, e⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hn (left_mem_Icc.2 h.le) (Ioo_subset_Icc_self hu) hu.1, hn (Ioo_subset_Icc_self hu) (right_mem_Icc.2 h.le) hu.2⟩
  · rw [h]; simp
  · have h1 := hn hy hx h
    rw [uIoo_of_gt h, uIoo_of_gt h1]
    rw [uIcc_of_gt h] at hn hc
    refine ⟨fun hv => ?_, ?_⟩
    · obtain ⟨u, hu, e⟩ := intermediate_value_Ioo h.le hc hv; exact ⟨u, hu, e⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hn (left_mem_Icc.2 h.le) (Ioo_subset_Icc_self hu) hu.1, hn (Ioo_subset_Icc_self hu) (right_mem_Icc.2 h.le) hu.2⟩

/-- The common point of the window. -/
def tu (ω : Side) (t : ℂ → ℂ) (u : ℂ) : Sph := pt (sg ω (t u))

namespace Mch

variable {E E' : SharedEnd} {O : Region} {a b : Arrival} {G G' : ℂ → ℂ} {ω : Side} {φ θ h θ' t : ℂ → ℂ} {ρ : ℝ}
  (M : Mch E E' O a b G G' ω φ θ h θ' t ρ)
include M

theorem symm : Mch E' E O b a G' G ω h θ' φ θ t ρ where
  cmp := Comp.symm M.cmp
  slit := M.slit'
  slit' := M.slit
  win := M.win'
  win' := M.win
  inn := M.inn'
  inn' := M.inn
  same := M.same.symm
  rad := M.rad
  chs :=
    { sym := M.chs.sym', sym' := M.chs.sym, cont := M.chs.cont, hol := M.chs.hol, inj := M.chs.inj, mem := M.chs.mem, up := M.chs.up,
      val := M.chs.val', val' := M.chs.val, port := by obtain ⟨c, h1, h2, h3⟩ := M.chs.port; exact ⟨c, h1, h3, h2⟩,
      cover := by obtain ⟨c, h1, h2, h3⟩ := M.chs.cover; exact ⟨c, h1, h3, h2⟩ }
  sym := M.sym'
  sym' := M.sym

theorem tbase {u : ℂ} (hu : u ∈ Up) : tu ω t u ∈ EndChart.base 2 :=
  mem_base (by rw [sg_im]; exact (M.chs.mem u hu).2) ((sg_ball ω).2 (M.chs.mem u hu).1)

theorem glue {u : ℂ} (hu : u ∈ Up) : a.place (tw ω E.ori) (pt (φ u)) = E.place (tu ω t u) := by
  obtain ⟨h1, h2⟩ := M.chs.val u hu
  rw [aplace M.slit _ h1, ← h2]
  exact (place_tw M.win ω (M.chs.mem u hu).1 (M.chs.mem u hu).2).symm

omit M in
theorem rup {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) : (u:ℂ) ∈ Up := ⟨real_ball hu, by rw [ofReal_im]⟩

/-- The real points of the slit. -/
theorem rglue {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) :
    a.stem.hydroChart (realPt (a.port (tw ω E.ori) + (tw ω E.ori).sign * (φ u).re)) = E.place (tu ω t u) := by
  rw [← M.glue (rup hu), M.sym.real hu, ofReal_re]
  exact (place_line _ _).symm

omit M in
theorem uIoo_in {x y : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) (hy : y ∈ Ioo (-1:ℝ) 1) : uIcc x y ⊆ Ioo (-1:ℝ) 1 := fun z hz => by
  rcases mem_uIcc.1 hz with h | h
  · exact ⟨hx.1.trans_le h.1, h.2.trans_lt hy.2⟩
  · exact ⟨hy.1.trans_le h.1, h.2.trans_lt hx.2⟩

theorem tcont {x y : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) (hy : y ∈ Ioo (-1:ℝ) 1) : ContinuousOn (fun q => tu ω t (value q)) (realPt '' uIcc x y) := by
  rintro _ ⟨u, hu, rfl⟩
  have hu' := uIoo_in hx hy hu
  have h1 : ContinuousWithinAt value (realPt '' uIcc x y) (realPt u) := by
    have h2 : ContinuousAt value (pt (u:ℂ)) := (OnePoint.continuousAt_coe).2 continuousAt_id
    exact h2.continuousWithinAt
  have h3 : ContinuousWithinAt (tu ω t) Up (u:ℂ) :=
    (OnePoint.continuous_coe.comp (sg_cont ω)).continuousAt.comp_continuousWithinAt (M.chs.cont _ (rup hu'))
  refine ContinuousWithinAt.comp (g := tu ω t) (f := value) (t := Up) h3 h1 ?_
  rintro _ ⟨v, hv, rfl⟩
  exact rup (uIoo_in hx hy hv)

theorem ncont {x y : ℝ} (hs : uIcc x y ⊆ Ioo (-1:ℝ) 1) : ContinuousOn (fun u : ℝ => (φ u).re) (uIcc x y) := fun _ hu =>
  (continuous_re.continuousAt.comp ((M.sym.deriv_at (real_ball (hs hu))).continuousAt.comp continuous_ofReal.continuousAt)).continuousWithinAt

/-- One bank of the slit, read in the window. -/
theorem bank_read {x y : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) (hy : y ∈ Ioo (-1:ℝ) 1) (hxy : x ≠ y) :
    (linePiece (a.port (tw ω E.ori) + (tw ω E.ori).sign * (φ x).re) (a.port (tw ω E.ori) + (tw ω E.ori).sign * (φ y).re)).map a.stem.hydroChart =
      ((linePiece x y).map fun q => tu ω t (value q)).map E.place := by
  obtain ⟨r, -⟩ := Comp_rm M.cmp
  have hs := uIoo_in hx hy
  have hT := M.tcont hx hy
  have hmT : MapsTo (fun q => tu ω t (value q)) (realPt '' uIcc x y) (EndChart.base 2) := by
    rintro _ ⟨u, hu, rfl⟩; exact M.tbase (rup (hs hu))
  rw [N17_2Chart.map_map (seg_cpt x y) base_compact (line_sub x y) hT hmT r.cts]
  refine (line_map (n := fun u : ℝ => (φ u).re) hxy (M.sym.mono.mono hs) (M.ncont hs) (r.cts.comp hT hmT) (M.slit.contF.mono ?_) fun u hu => ?_).symm
  · rintro _ ⟨u, -, rfl⟩; exact N1_1.pt_mem_cl (by rw [ofReal_im])
  · exact (M.rglue (hs hu)).symm

/-- One bank passes from the second slit to the first. -/
theorem bank_pass {x y : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) (hy : y ∈ Ioo (-1:ℝ) 1) (hxy : x ≠ y)
    (hs : ((linePiece (b.port (tw ω E'.ori) + (tw ω E'.ori).sign * (h x).re) (b.port (tw ω E'.ori) + (tw ω E'.ori).sign * (h y).re)).map
      b.stem.hydroChart).suffixOf b.stem) :
    ((linePiece (a.port (tw ω E.ori) + (tw ω E.ori).sign * (φ x).re) (a.port (tw ω E.ori) + (tw ω E.ori).sign * (φ y).re)).map
      a.stem.hydroChart).suffixOf a.stem := by
  obtain ⟨r, r'⟩ := Comp_rm M.cmp
  rw [M.symm.bank_read hx hy hxy] at hs
  rw [M.bank_read hx hy hxy]
  have hT := M.tcont hx hy
  have hmT : MapsTo (fun q => tu ω t (value q)) (realPt '' uIcc x y) (EndChart.base 2) := by
    rintro _ ⟨u, hu, rfl⟩; exact M.tbase (rup (uIoo_in hx hy hu))
  set L := (linePiece x y).map fun q => tu ω t (value q)
  have hL : L.trace ⊆ EndChart.base 2 := by
    rw [(N7_4Fin.map_facts' (hT.mono (line_sub x y))).2.2]
    rintro _ ⟨q, hq, rfl⟩; exact hmT (line_sub x y hq)
  have hback : ∀ {E : SharedEnd} {X : Curve}, Rm E O → X.trace ⊆ EndChart.base 2 → (X.map E.place).map E.inv = X := fun {E X} r hX => by
    rw [N17_2Chart.map_map base_compact r.img_compact hX r.cts (mapsTo_image _ _) r.inv_cont]
    exact (N17_2Chart.map_congr hX fun q hq => r.inv_place hq).trans (N7_4Fin.map_ident _)
  have hinj : ∀ {E : SharedEnd}, Rm E O → InjOn E.inv (E.place '' EndChart.base 2) := fun {E} r => by
    rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ e
    rw [r.inv_place hq, r.inv_place hq'] at e; rw [e]
  have h1 := suffix_im (r'.inv_cont.mono (M.inn'.trans Rm.sub_img)) ((hinj r').mono (M.inn'.trans Rm.sub_img)) hs
  rw [hback r' hL, ← r'.stop_in M.inn', ← M.same, r.stop_in M.inn] at h1
  have hSb : (a.stem.map E.inv).trace ⊆ EndChart.base 2 := by
    rw [(N7_4Fin.map_facts' (r.inv_cont.mono (M.inn.trans Rm.sub_img))).2.2]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨q', hq', rfl⟩ := Rm.sub_img (M.inn hq)
    rw [r.inv_place hq']; exact hq'
  have h2 := suffix_im (r.cts.mono hSb) (r.inj.mono hSb) h1
  have h3 : (a.stem.map E.inv).map E.place = a.stem := by
    rw [N17_2Chart.map_map r.img_compact base_compact (M.inn.trans Rm.sub_img) r.inv_cont (by
      rintro _ ⟨q, hq, rfl⟩; rw [r.inv_place hq]; exact hq) r.cts]
    refine (N17_2Chart.map_congr (g := id) (M.inn.trans Rm.sub_img) ?_).trans (N7_4Fin.map_ident _)
    rintro _ ⟨q, hq, rfl⟩
    show E.place (E.inv (E.place q)) = _
    rw [r.inv_place hq]; rfl
  rwa [h3] at h2

/-- Injectivity on one bank passes from the second slit to the first. -/
theorem inj_pass {x y : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) (hy : y ∈ Ioo (-1:ℝ) 1)
    (hs : InjOn b.stem.hydroChart (realPt '' uIoo (b.port (tw ω E'.ori) + (tw ω E'.ori).sign * (h x).re) (b.port (tw ω E'.ori) + (tw ω E'.ori).sign * (h y).re))) :
    InjOn a.stem.hydroChart (realPt '' uIoo (a.port (tw ω E.ori) + (tw ω E.ori).sign * (φ x).re) (a.port (tw ω E.ori) + (tw ω E.ori).sign * (φ y).re)) := by
  obtain ⟨r, r'⟩ := Comp_rm M.cmp
  have hsub := uIoo_in hx hy
  have key : ∀ v ∈ uIoo (a.port (tw ω E.ori) + (tw ω E.ori).sign * (φ x).re) (a.port (tw ω E.ori) + (tw ω E.ori).sign * (φ y).re),
      ∃ u ∈ uIoo x y, v = a.port (tw ω E.ori) + (tw ω E.ori).sign * (φ u).re := fun v hv => by
    have e : v = a.port (tw ω E.ori) + (tw ω E.ori).sign * ((tw ω E.ori).sign * (v - a.port (tw ω E.ori))) := by rw [← mul_assoc, sgn_sq]; ring
    rw [e, uIoo_aff] at hv
    obtain ⟨u, hu, e1⟩ := (uIoo_par (M.sym.mono.mono hsub) (M.ncont hsub) _).1 hv
    exact ⟨u, hu, by rw [e1]; exact e⟩
  rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ e
  obtain ⟨u, hu, rfl⟩ := key v hv
  obtain ⟨u', hu', rfl⟩ := key v' hv'
  have h1 := hsub (uIoo_subset_uIcc_self hu)
  have h2 := hsub (uIoo_subset_uIcc_self hu')
  rw [M.rglue h1, M.rglue h2] at e
  have e1 := congrArg E'.place (r.inj (M.tbase (rup h1)) (M.tbase (rup h2)) e)
  rw [← M.symm.rglue h1, ← M.symm.rglue h2] at e1
  have hb : ∀ {u : ℝ}, u ∈ uIoo x y → b.port (tw ω E'.ori) + (tw ω E'.ori).sign * (h u).re ∈
      uIoo (b.port (tw ω E'.ori) + (tw ω E'.ori).sign * (h x).re) (b.port (tw ω E'.ori) + (tw ω E'.ori).sign * (h y).re) := fun {u} hu => by
    rw [uIoo_aff]; exact (uIoo_par (M.sym'.mono.mono hsub) (M.symm.ncont hsub) _).2 ⟨u, hu, rfl⟩
  have e2 := N43_3Fin.realPt_injective (hs ⟨_, hb hu, rfl⟩ ⟨_, hb hu', rfl⟩ e1)
  have e3 := congrArg (fun z => (tw ω E'.ori).sign * z) (add_left_cancel e2)
  simp only [← mul_assoc, sgn_sq, one_mul] at e3
  rw [M.sym'.mono.injOn h1 h2 e3]

/-- The two corners at one side of the window. -/
theorem ends_at {c : ℝ} (hφ : φ c = (-a.width : ℝ)) (s : Side) :
    a.port s = a.port (tw ω E.ori) + (tw ω E.ori).sign * (φ (if s = tw ω E.ori then (0:ℝ) else c : ℝ)).re := by
  have h0 := M.sym.zero_re
  by_cases hs : s = tw ω E.ori
  · rw [ite_eq_left hs, h0, hs]; ring
  · rw [ite_eq_right hs, hφ, ofReal_re]
    generalize tw ω E.ori = s' at hs
    cases s <;> cases s' <;> simp [Arrival.port, Arrival.width, Side.sign, Side.select] at hs ⊢

/-- **The seam of the second landing gives the seam of the first.** -/
theorem seam (hu : ∀ p, a.atSeam p → p = a.seam) : ∃ u₀ ∈ Ioo (-1:ℝ) 0, a.seam = a.port (tw ω E.ori) + (tw ω E.ori).sign * (φ u₀).re ∧
    b.seam = b.port (tw ω E'.ori) + (tw ω E'.ori).sign * (h u₀).re := by
  obtain ⟨c, hc, c1, c2⟩ := M.chs.port
  have hc1 : c ∈ Ioo (-1:ℝ) 1 := ⟨hc.1, hc.2.trans one_pos⟩
  have h01 : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  have hsub : Icc c 0 ⊆ Ioo (-1:ℝ) 1 := fun z hz => ⟨hc.1.trans_le hz.1, hz.2.trans_lt one_pos⟩
  set s' := tw ω E'.ori with hs'
  set s := tw ω E.ori with hs
  -- the parameter of the seam
  have hq : s'.sign * (b.seam - b.port s') ∈ Ioo (-b.width) 0 := by
    have h1 : b.corners.1 < b.seam ∧ b.seam < b.corners.2 := M.slit'.mid
    clear_value s'
    cases s' <;> simp only [port_l, port_r, Arrival.width, Side.sign] <;> constructor <;> linarith [h1.1, h1.2]
  have hcont : ContinuousOn (fun u : ℝ => (h u).re) (Icc c 0) := by
    have := M.symm.ncont (x := c) (y := 0) (by rw [uIcc_of_lt hc.2]; exact hsub)
    rwa [uIcc_of_lt hc.2] at this
  obtain ⟨u₀, hu₀, e₀⟩ := intermediate_value_Ioo hc.2.le hcont (by simp only [c2, ofReal_re, M.sym'.zero_re]; exact hq)
  have hu1 : u₀ ∈ Ioo (-1:ℝ) 1 := hsub (Ioo_subset_Icc_self hu₀)
  have hbs : b.seam = b.port s' + s'.sign * (h u₀).re := by
    simp only at e₀
    rw [e₀, ← mul_assoc, sgn_sq]; ring
  refine ⟨u₀, ⟨hu1.1, hu₀.2⟩, (hu _ ⟨?_, fun σ => ?_⟩).symm, hbs⟩
  · -- between the corners
    have h1 : (φ u₀).re ∈ Ioo (-a.width) 0 := by
      have h2 := M.sym.mono hc1 hu1 hu₀.1
      have h3 := M.sym.mono hu1 h01 hu₀.2
      simp only [c1, ofReal_re, M.sym.zero_re] at h2 h3
      exact ⟨h2, h3⟩
    clear_value s
    cases s <;> simp only [port_l, port_r, Arrival.width, Side.sign] at h1 ⊢ <;> constructor <;> linarith [h1.1, h1.2]
  · -- the bank toward one corner
    obtain ⟨e, he, hne, ha, σ', hb⟩ : ∃ e ∈ Ioo (-1:ℝ) 1, u₀ ≠ e ∧ a.port σ = a.port s + s.sign * (φ e).re ∧
        ∃ σ', b.port σ' = b.port s' + s'.sign * (h e).re := by
      by_cases h1 : σ = s
      · refine ⟨0, h01, hu₀.2.ne, ?_, s', ?_⟩
        · have := M.ends_at c1 σ; rwa [ite_eq_left h1] at this
        · have := M.symm.ends_at c2 s'; rwa [ite_eq_left hs'] at this
      · refine ⟨c, hc1, hu₀.1.ne', ?_, s'.opp, ?_⟩
        · have := M.ends_at c1 σ; rwa [ite_eq_right h1] at this
        · have := M.symm.ends_at c2 s'.opp
          rwa [ite_eq_right (by rw [← hs']; cases s' <;> simp [Side.opp])] at this
    have h1 := M.slit'.bank σ'
    have h2 := M.slit'.inj σ'
    rw [hbs, hb] at h1 h2
    refine ⟨?_, ?_⟩
    · unfold Arrival.bankArc
      rw [ha]
      exact M.bank_pass hu1 he hne h1
    · rw [ha]
      exact M.inj_pass hu1 he h2

end Mch

end IGBlueprint.Lib.N63_6Fin
