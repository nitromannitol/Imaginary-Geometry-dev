import IGBlueprint.Lib.N72_7FinFstTur
import IGBlueprint.Lib.N72_7FinFstLaw
import IGBlueprint.Lib.N72_7FinFnrPar

/-!
# Node 72.7, `StartStep`: a pair with one distant mark starts as a bare sample

`startStep : StartStep`. The pair is turned so that it starts at the angle `0` and opened near its start, with one of two poles (`-1` or `-i`), so that the mark is not at the pole.
For each pole `base` gives one measurable set for all gaps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Fst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N72_5Fin (sE sym_sE Vw)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N40_2Rep (tw turnA)
open IGBlueprint.Lib.N72_0Fin.Loj (op Fit lc nrm meas_nrm lc_same kap meas_loc meas_W)
open IGBlueprint.Lib.N72_7Fin.Fnr (Start Starts Usual StartStep)

variable {p : ConeProfile} {x R y c : ℝ}

/-- The word with one mark at the gap `y`, seen from the start `0`. -/
abbrev on (y c : ℝ) : CircleWord := .one 0 (0 + y) c

theorem on_offset (y c : ℝ) (i : (on y c).Idx) : (on y c).offset i = 0 := by
  have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst hi
  show 2 * π * ((0 : ℤ) : ℝ) = 0
  simp

theorem on_total (y c : ℝ) : (on y c).total = c := Fin.sum_univ_one _

theorem on_kap (q C y c : ℝ) : kap q C (on y c) = C := by
  unfold kap
  rw [Finset.sum_eq_zero fun i _ => by rw [on_offset, mul_zero], zero_div, add_zero]

/-- The place of the pole. -/
def pl (x : ℝ) : ℂ := star ((x : ℂ) + Complex.I) / ((x : ℂ) + Complex.I)

theorem on_fit (hc : -2 < c) (hR : 0 < R) (hR1 : 8 * R < 1) (hy : y ∈ Icc (10 * R) (2 * π - 10 * R)) (hp : cis y ≠ pl x) : Fit (on y c) x R where
  legal := N35_2Fin.one_legal ⟨by linarith [hy.1], by linarith [hy.2]⟩ hc
  zero := rfl
  pos := hR
  small := hR1
  gap i := by
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hi
    have : (on y c).gap (0 : Fin 1) = y := by
      show 0 + y + 2 * π * ((0 : ℤ) : ℝ) - 0 = y
      simp
    show (on y c).gap (0 : Fin 1) ∈ _
    rw [this]; exact hy
  pole i := by
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hi
    have h1 : (op (on y c) x R).poleImage = pl x := by
      show cis 0 * star _ / _ = _
      rw [show cis 0 = 1 by simp [cis], one_mul]; rfl
    rw [h1]
    show cis (0 + y) ≠ _
    rwa [zero_add]

theorem pl_zero : pl 0 = -1 := by
  unfold pl
  simp [Complex.I_ne_zero]

theorem pl_one : pl 1 = -Complex.I := by
  have h : ((1 : ℝ) : ℂ) + Complex.I ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this
  unfold pl
  rw [div_eq_iff h]
  apply Complex.ext <;> simp

theorem half_pole : cis (π / 2) ≠ pl 0 ∧ cis (π / 2) ≠ pl 1 := by
  have h : cis (π / 2) = Complex.I := by
    unfold cis; push_cast; exact Complex.exp_pi_div_two_mul_I
  rw [h, pl_zero, pl_one]
  constructor
  · intro h; have := congrArg Complex.im h; simp at this
  · intro h; have := congrArg Complex.im h; simp at this; norm_num at this

theorem tw_one (w y c : ℝ) : tw (-w) (.one w (w + y) c) = on y c := by
  show (⟨w + -w, [(w + y + -w, c, 0)]⟩ : CircleWord) = ⟨0, [(0 + y, c, 0)]⟩
  rw [show w + -w = 0 by ring, show w + y + -w = 0 + y by ring]

theorem Fx_turn (n : ℕ) (d : ℝ) (r : Radial) : Fx x R (turnA n d r) = Fx x R r := by
  have h : dr (turnA n d r) = dr r := funext fun s => add_sub_add_right_eq_sub (r.W s) (r.W 0) d
  funext q; unfold Fx; rw [h]

/-- **One pole.** -/
theorem base (hp : N72_3Fin.Fit p) {𝒢 : Set HField} (h𝒢 : ∀ᵐ g ∂(Word.bare).field p.K, g ∈ 𝒢) {δ : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hpl : cis (π / 2) ≠ pl x)
    (hR : 0 < R) (hR1 : 8 * R < 1) (hRδ : R < δ) : ∃ 𝒜 : Set DiskPair, MeasurableSet 𝒜 ∧
      (∀ w, ∀ y ∈ Icc (10 * R) (2 * π - 10 * R), cis y ≠ pl x → ∀ᵐ u ∂diskK p.K (-p.b) p.C (.one w (w + y) p.c), u ∈ 𝒜) ∧
      ∀ u ∈ 𝒜, Starts p 𝒢 δ (R / 200) u := by
  have hK : 4 < p.K := hp.1.1
  have hK0 : 0 < p.K := by linarith
  have hc : -2 < p.c := N72_3Fin.low hp
  have hpi := Real.pi_gt_three
  have hy₀ : π / 2 ∈ Icc (10 * R) (2 * π - 10 * R) := ⟨by linarith, by linarith⟩
  have hV : Fit (on (π / 2) p.c) x R := on_fit hc hR hR1 hy₀ hpl
  set V := on (π / 2) p.c with hVd
  obtain ⟨β, lb, lb0⟩ := sym_sE.exists_lift
  have hA : ∀ᵐ u ∂diskK p.K (-p.b) p.C V, AllGen u.1.W := by
    have h1 : (diskK p.K (-p.b) p.C V).map Prod.fst = radial p.K (-p.b / √p.K) V := ((N35_2Fin.diskK_spec p.K (-p.b) p.C hK0).2 V hV.legal.1).1.1
    have h2 := N23_1Fin.ae_allGen (q := p.K) (ρ := p.c) (μ := -p.b / √p.K) (w := 0) (x := π / 2) hK0 hc ⟨by positivity, by linarith⟩
    exact ae_of_ae_map measurable_fst.aemeasurable (by rw [h1]; exact h2)
  obtain ⟨𝒮, f, m1, m2, m3, m4⟩ := exists_set (b := -p.b) (C₀ := p.C) hK hV hA lb lb0 h𝒢
  have hl : Measurable (lc V x R p.K (-p.b) p.C) := meas_loc hV.valid (-p.b) p.C
  set Λ : DiskPair → Fld (hCap (2 * R)) := fun u => lc V x R p.K (-p.b) p.C (nrm p.K p.c (u.2, u.1.W 0)) with hΛ
  have hΛm : Measurable Λ := hl.comp ((meas_nrm p.K p.c).comp (measurable_snd.prodMk ((meas_W 0).comp measurable_fst)))
  refine ⟨{u | u.1 ∈ N21_3.Cset ∧ Λ u ∈ 𝒮 ∧ f (Λ u) = Fx x R u.1}, ?_, fun w y hy hyp => ?_, ?_⟩
  · exact (measurable_fst N21_3.measurableSet_Cset).inter ((hΛm m1).inter (measurableSet_eq_fun (m2.comp hΛm) ((meas_Fx x R).comp measurable_fst)))
  · set U : CircleWord := .one w (w + y) p.c with hUd
    have hU : Fit (on y p.c) x R := on_fit hc hR hR1 hy hyp
    have hUl : U.legal := N35_2Fin.one_legal ⟨by linarith [hy.1], by linarith [hy.2]⟩ hc
    have h1 := m3 (on y p.c) p.C hU
    rw [lc_same hU hV ((on_total _ _).trans (on_total _ _).symm) ((on_kap _ _ _ _).trans (on_kap _ _ _ _).symm), ← tw_one w y p.c,
      N72_0Fin.Vis.ker_tw hK0 hUl.1 (N24_2Fin.not_killed_of_legal hUl)] at h1
    have hm : Measurable fun u : DiskPair => (turnA U.data.length (-w) u.1, N36_2Fin.Rad.rot (- -w) (-(-w * (1 + U.total / 2) / √p.K)) u.2) :=
      ((N40_2Rep.measurable_turnA _ _).comp measurable_fst).prodMk ((N36_2Fin.Rad.meas_rot _ _).comp measurable_snd)
    obtain ⟨ε, hε, he⟩ := N35_2Fin.exists_cls hUl
    have h2 : (diskK p.K (-p.b) p.C U).map Prod.fst = radial p.K (-p.b / √p.K) U := ((N35_2Fin.diskK_spec p.K (-p.b) p.C hK0).2 U hUl.1).1.1
    have h3 := N24_2Fin.ae_rg (μ := -p.b / √p.K) hK0 hε he
    rw [← h2] at h3
    have hW : ∀ᵐ u ∂diskK p.K (-p.b) p.C U, u.1.W 0 = w := by
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h3] with u hu
      exact (hu.reg (o := ⟨U, Complex.I, 1, 1⟩) rfl).zero
    filter_upwards [ae_of_ae_map hm.aemeasurable h1, ae_of_ae_map measurable_fst.aemeasurable h3, hW] with u a1 a2 a3
    have e1 : nrm p.K p.c (u.2, u.1.W 0) = N36_2Fin.Rad.rot (- -w) (-(-w * (1 + U.total / 2) / √p.K)) u.2 := by
      unfold nrm
      rw [a3, show U.total = p.c from Fin.sum_univ_one _, neg_neg, show -(-w * (1 + p.c / 2) / √p.K) = w * ((1 + p.c / 2) / √p.K) by ring]
    refine ⟨a2.gp.cset, ?_, ?_⟩
    · show lc V x R p.K (-p.b) p.C _ ∈ 𝒮
      rw [e1]; exact a1.1
    · show f (lc V x R p.K (-p.b) p.C _) = _
      rw [e1, ← Fx_turn U.data.length (-w)]; exact a1.2
  · rintro u ⟨a1, a2, a3⟩
    obtain ⟨r, k, g, G, a4⟩ := m4 _ a2
    have hu := Fx_inv hR hR1 G.reg a1.1 (a3.symm.trans a4)
    obtain ⟨O, o1, o2, o3⟩ := N72_7Fin.exists_amb 0 0
    refine ⟨g, G.mem, mm x R, eT x R β, Vw 0 0, O, 2 / 5, ?_⟩
    exact
      { ext := mm_ext hR hR1
        inj := mm_inj hR hR1
        sub := mm_sub hR hR1
        small := mm_small hR hR1 hRδ
        zero := mm_zero
        pos := by norm_num
        real := mm_real hR hR1
        near := mm_near hR hR1 hx
        onto := fun c hi hc => mm_onto hR hR1 hx c hi hc
        upper := G.up
        neg := fun ε hε => by
          obtain ⟨t, ht, z, hz, e⟩ := G.ray .left ε hε
          refine ⟨t, ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, z, ?_, e.symm⟩
          have h : 0 < (-1 : ℝ) * z := hz
          linarith
        path := fun t ht hs => start_path hR hR1 hx G.reg G.all hu G.cut G.fin G.pre ht hs
        turn := start_turn hR hR1 lb
        flat := fun z hz => start_flat hR hR1 lb lb0 hz
        opn := o1
        win := o2
        here := fun z hz => start_here o3 hz
        field := by
          rw [root_rot hR hR1 hK0 lb]
          exact start_field hR hR1 hK hV (on_total _ _) (on_offset _ _) lb G.res G.fld }

/-- **`StartStep`.** -/
theorem startStep : StartStep := by
  intro p hp 𝒢 h𝒢 δ hδ
  obtain ⟨R, hR, hR1, h10⟩ : ∃ R : ℝ, 0 < R ∧ 8 * R < 1 ∧ 10 * R ≤ δ :=
    ⟨min (δ / 10) (1 / 10), by positivity, by linarith [min_le_right (δ / 10) (1 / 10 : ℝ)], by linarith [min_le_left (δ / 10) (1 / 10 : ℝ)]⟩
  have hRδ : R < δ := by linarith
  obtain ⟨𝒜, a1, a2, a3⟩ := base hp h𝒢 (x := 0) ⟨le_rfl, zero_le_one⟩ half_pole.1 hR hR1 hRδ
  obtain ⟨ℬ, b1, b2, b3⟩ := base hp h𝒢 (x := 1) ⟨zero_le_one, le_rfl⟩ half_pole.2 hR hR1 hRδ
  refine ⟨R / 200, by positivity, 𝒜 ∪ ℬ, a1.union b1, fun w y hy => ?_, fun u hu => hu.elim (a3 u) (b3 u)⟩
  have hy' : y ∈ Icc (10 * R) (2 * π - 10 * R) := ⟨h10.trans hy.1, by linarith [hy.2]⟩
  by_cases h : cis y = pl 0
  · have h1 : cis y ≠ pl 1 := fun h2 => by
      rw [h, pl_zero, pl_one] at h2
      have := congrArg Complex.re h2
      simp at this
    exact (b2 w y hy' h1).mono fun u hu => Or.inr hu
  · exact (a2 w y hy' h).mono fun u hu => Or.inl hu

end IGBlueprint.Lib.N72_7Fin.Fst
