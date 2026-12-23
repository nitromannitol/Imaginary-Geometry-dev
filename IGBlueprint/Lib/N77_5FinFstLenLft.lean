import IGBlueprint.Lib.N77_2FinRlf
import IGBlueprint.Lib.N36_2FinLnk
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N34_3_StripChart
import IGBlueprint.Lib.N1_1Join

/-!
# Node 77.5, `LensStep`: two lifts over a common piece of their curves

`Same b b' p q p' q' θ`: the lines `b` and `b'` agree, after the change of time `θ`, from the time `p` to the time `q` of `b`.
`exists_theta`: a common head (`p = 0`) or a common tail (`p = 1`) of two curves gives the change of time below the exponential map.
`mk_same`: it lifts to the lines if the lines agree at one time.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology

namespace IGBlueprint.Lib.N77_5FinFst.Len

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (lineArc)

local notation "I" => unitInterval

/-- The exponential image of the line `b`, on the clock `[0,1]`. -/
abbrev ex (b : Passage) (t : ℝ) : Sph := expPacked (pt (lineArc b.pos t))

theorem ex_mid {b : Passage} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ex b t = pt (Complex.exp (b.pos (N29_5Fin.lt t))) := by
  rw [ex, N29_5Fin.lineArc_mid ht]
  exact N34_3.expPacked_packed_gap _

theorem ex_zero (b : Passage) : ex b 0 = pt 0 := by
  rw [ex, N29_5Fin.lineArc_zero]
  exact N34_3.expPacked_neg_one

theorem ex_one (b : Passage) : ex b 1 = pole := by
  rw [ex, N29_5Fin.lineArc_one]
  exact N34_3.expPacked_one

/-- Finite points other than `0` are visited at inner times. -/
theorem inner {b : Passage} {t : ℝ} (ht : t ∈ I) {z : ℂ} (hz : z ≠ 0) (h : ex b t = pt z) :
    t ∈ Ioo (0 : ℝ) 1 ∧ Complex.exp (b.pos (N29_5Fin.lt t)) = z := by
  rcases N29_5Fin.Icc_cases ht with rfl | rfl | h'
  · rw [ex_zero] at h
    exact absurd (OnePoint.coe_injective h).symm hz
  · rw [ex_one] at h
    exact absurd h (OnePoint.infty_ne_coe _)
  · rw [ex_mid h'] at h
    exact ⟨h', OnePoint.coe_injective h⟩

/-- The clock of the curve `X` below the line `b`, as real functions. -/
structure Clk (X : Curve) (b : Passage) (φ ψ : ℝ → ℝ) : Prop where
  mono : StrictMonoOn φ I
  cφ : ContinuousOn φ I
  cψ : ContinuousOn ψ I
  mφ : MapsTo φ I I
  mψ : MapsTo ψ I I
  φψ : ∀ t ∈ I, φ (ψ t) = t
  ψφ : ∀ t ∈ I, ψ (φ t) = t
  zero : φ 0 = 0
  one : φ 1 = 1
  run : ∀ t ∈ I, X.run (φ t) = ex b t

theorem exists_clk {X : Curve} {b : Passage} (h : b.lifts X) : ∃ φ ψ, Clk X b φ ψ := by
  obtain ⟨E, h1, h2, h3, h4, h5⟩ := N77_2Fin.line_clock (N77_2Fin.proper_of_line h.1).1
  rw [h.2] at h5
  refine ⟨fun t => E (projIcc 0 1 zero_le_one t), fun t => E.symm (projIcc 0 1 zero_le_one t), ?_, ?_, ?_, fun t _ => (E _).2,
    fun t _ => (E.symm _).2, fun t ht => ?_, fun t ht => ?_, ?_, ?_, fun t ht => ?_⟩
  · intro s hs t ht hst
    dsimp only
    rw [projIcc_of_mem _ hs, projIcc_of_mem _ ht]
    exact h1 (show (⟨s, hs⟩ : I) < ⟨t, ht⟩ from hst)
  · exact (continuous_subtype_val.comp (E.continuous.comp continuous_projIcc)).continuousOn
  · exact (continuous_subtype_val.comp (E.symm.continuous.comp continuous_projIcc)).continuousOn
  · simp only [projIcc_val, E.apply_symm_apply]
    rw [projIcc_of_mem _ ht]
  · simp only [projIcc_val, E.symm_apply_apply]
    rw [projIcc_of_mem _ ht]
  · rw [N1_1J.proj_zero, h3]; rfl
  · rw [N1_1J.proj_one, h4]; rfl
  · rw [h5, projIcc_of_mem _ ht]

/-- An affine piece of a path which is constant on no interval. -/
theorem nc_affine {F : ℝ → Sph} (h : N36_2Fin.NC F) {p q : ℝ} (hp : p ∈ I) (hq : q ∈ I) (hne : p ≠ q) :
    N36_2Fin.NC fun x => F (p + (q - p) * x) := by
  intro x hx y hy hxy
  by_contra! hn
  have hm : ∀ z ∈ I, p + (q - p) * z ∈ I := fun z hz => by
    constructor <;> nlinarith [hp.1, hp.2, hq.1, hq.2, hz.1, hz.2]
  have hq0 : q - p ≠ 0 := sub_ne_zero.2 hne.symm
  have key : ∀ w ∈ uIcc (p + (q - p) * x) (p + (q - p) * y), F w = F (p + (q - p) * x) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := intermediate_value_uIcc (f := fun z => p + (q - p) * z) (a := x) (b := y) (by fun_prop) hw
    rw [uIcc_of_le hxy.le] at hz
    exact hn z hz
  have hd : p + (q - p) * x ≠ p + (q - p) * y := fun e => hxy.ne (mul_left_cancel₀ hq0 (add_left_cancel e))
  rcases lt_or_gt_of_ne hd with h1 | h1
  · obtain ⟨t, ht, h2⟩ := h _ (hm x hx) _ (hm y hy) h1
    exact h2 (key t (Icc_subset_uIcc ht))
  · obtain ⟨t, ht, h2⟩ := h _ (hm y hy) _ (hm x hx) h1
    exact h2 ((key t (Icc_subset_uIcc' ht)).trans (key _ right_mem_uIcc).symm)

/-- **A common piece with one common end time `p`**, `0` or `1`, gives a change of time below the exponential map. -/
theorem exists_theta {X X' : Curve} {b b' : Passage} {φ ψ φ' ψ' : ℝ → ℝ} (hc : Clk X b φ ψ) (hc' : Clk X' b' φ' ψ') {p q q' : ℝ}
    (hp : p = 0 ∨ p = 1) (hq : q ∈ I) (hq' : q' ∈ I) (hpq : p ≠ q) (hpq' : p ≠ q') (h : X.part p q = X'.part p q') :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (uIcc p (ψ q)) ∧ MapsTo θ (uIcc p (ψ q)) I ∧ θ p = p ∧ θ (ψ q) = ψ' q' ∧
      ∀ y ∈ uIcc p (ψ q), ex b' (θ y) = ex b y := by
  have hpI : p ∈ I := by rcases hp with rfl | rfl; exacts [⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩]
  have fix : φ p = p ∧ ψ p = p ∧ ψ' p = p := by
    rcases hp with rfl | rfl
    · exact ⟨hc.zero, by have := hc.ψφ 0 hpI; rwa [hc.zero] at this, by have := hc'.ψφ 0 hpI; rwa [hc'.zero] at this⟩
    · exact ⟨hc.one, by have := hc.ψφ 1 hpI; rwa [hc.one] at this, by have := hc'.ψφ 1 hpI; rwa [hc'.one] at this⟩
  have nc : ∀ {Z : Curve} {d : Passage} {φ ψ : ℝ → ℝ}, Clk Z d φ ψ → N36_2Fin.NC Z.run := fun {Z d φ ψ} hd =>
    N36_2Fin.rep_nc (by
      have h0 := hd.run 0 ⟨le_rfl, zero_le_one⟩
      have h1 := hd.run 1 ⟨zero_le_one, le_rfl⟩
      rw [hd.zero, ex_zero] at h0
      rw [hd.one, ex_one] at h1
      change Z.run 0 ≠ Z.run 1
      rw [h0, h1]
      exact OnePoint.coe_ne_infty _)
  have cn : ∀ (Z : Curve) (r : ℝ), ContinuousOn (fun x => Z.run (p + (r - p) * x)) I := fun Z r =>
    ((N17_2Window.continuous_run Z).comp (by fun_prop)).continuousOn
  obtain ⟨e, he⟩ := N36_2Fin.same_clock (cn X q) (cn X' q') (nc_affine (nc hc) hpI hq hpq) (nc_affine (nc hc') hpI hq' hpq') h
  have hq0 : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
  -- the affine time
  have hψq := hc.mψ hq
  have sub : uIcc p (ψ q) ⊆ I := uIcc_subset_Icc hpI hψq
  have aff : ∀ y ∈ uIcc p (ψ q), (φ y - p) / (q - p) ∈ I := by
    intro y hy
    have hyI := sub hy
    rcases lt_or_gt_of_ne hpq with h1 | h1
    · have h2 : p ≤ ψ q := by
        rw [← fix.1, ← hc.φψ q hq, hc.mono.lt_iff_lt hpI hψq] at h1
        exact h1.le
      rw [uIcc_of_le h2] at hy
      have h3 := hc.mono.monotoneOn hpI hyI hy.1
      have h4 := hc.mono.monotoneOn hyI hψq hy.2
      rw [fix.1] at h3
      rw [hc.φψ q hq] at h4
      exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    · have h2 : ψ q ≤ p := by
        have h1' : q < p := h1
        rw [← fix.1, ← hc.φψ q hq, hc.mono.lt_iff_lt hψq hpI] at h1'
        exact h1'.le
      rw [uIcc_of_ge h2] at hy
      have h3 := hc.mono.monotoneOn hyI hpI hy.2
      have h4 := hc.mono.monotoneOn hψq hyI hy.1
      rw [fix.1] at h3
      rw [hc.φψ q hq] at h4
      exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith), (div_le_one_of_neg (by linarith)).2 (by linarith)⟩
  have hm : ∀ z ∈ I, p + (q' - p) * z ∈ I := fun z hz => by
    constructor <;> nlinarith [hpI.1, hpI.2, hq'.1, hq'.2, hz.1, hz.2]
  let ε : ℝ → ℝ := fun x => e (projIcc 0 1 zero_le_one x)
  have εc : Continuous ε := continuous_subtype_val.comp (e.continuous.comp continuous_projIcc)
  have ε0 : ε 0 = 0 := by
    show ((e (projIcc 0 1 zero_le_one 0) : I) : ℝ) = 0
    rw [N1_1J.proj_zero]
    exact congrArg Subtype.val e.map_bot
  have ε1 : ε 1 = 1 := by
    show ((e (projIcc 0 1 zero_le_one 1) : I) : ℝ) = 1
    rw [N1_1J.proj_one]
    exact congrArg Subtype.val e.map_top
  refine ⟨fun y => ψ' (p + (q' - p) * ε ((φ y - p) / (q - p))), ?_, fun y _ => hc'.mψ (hm _ (e _).2), ?_, ?_, fun y hy => ?_⟩
  · refine hc'.cψ.comp ?_ fun y _ => hm _ (e _).2
    exact continuousOn_const.add (continuousOn_const.mul
      (εc.comp_continuousOn (((hc.cφ.mono sub).sub continuousOn_const).div_const _)))
  · simp only [fix.1, sub_self, zero_div, ε0, mul_zero, add_zero, fix.2.2]
  · simp only [hc.φψ q hq, div_self hq0, ε1, mul_one, add_sub_cancel]
  · have h1 := he ⟨_, aff y hy⟩
    have h2 : p + (q - p) * ((φ y - p) / (q - p)) = φ y := by rw [mul_div_cancel₀ _ hq0]; ring
    have h3 : ((e ⟨_, aff y hy⟩ : I) : ℝ) = ε ((φ y - p) / (q - p)) := by
      show _ = ((e (projIcc 0 1 zero_le_one _) : I) : ℝ)
      rw [projIcc_of_mem _ (aff y hy)]
    simp only [h2, h3] at h1
    rw [hc.run y (sub hy)] at h1
    rw [h1, ← hc'.run _ (hc'.mψ (hm _ (e _).2)), hc'.φψ _ (hm _ (e _).2)]

/-- The lines agree up to the change of time `θ`. -/
structure Same (b b' : Passage) (p q p' q' : ℝ) (θ : ℝ → ℝ) : Prop where
  pq : p < q
  mono : StrictMonoOn θ (Icc p q)
  cont : ContinuousOn θ (Icc p q)
  lo : θ p = p'
  hi : θ q = q'
  run : ∀ y ∈ Icc p q, lineArc b'.pos (θ y) = lineArc b.pos y

/-- **The change of time lifts** if the lines agree at one inner time. -/
theorem mk_same {b b' : Passage} (hb : b.line) (hb' : b'.line) {p q p' q' : ℝ} {θ : ℝ → ℝ} (hpq : p < q) (hI : Icc p q ⊆ I)
    (hc : ContinuousOn θ (Icc p q)) (hm : MapsTo θ (Icc p q) I) (h0 : θ p = p') (h1 : θ q = q') (hpq' : p' ≤ q')
    (he : ∀ y ∈ Icc p q, ex b' (θ y) = ex b y) {y₀ : ℝ} (hy : y₀ ∈ Icc p q ∩ Ioo 0 1) (hy' : lineArc b'.pos (θ y₀) = lineArc b.pos y₀) :
    Same b b' p q p' q' θ := by
  have pb := (N77_2Fin.proper_of_line hb).1
  have pb' := (N77_2Fin.proper_of_line hb').1
  have mid : ∀ y ∈ Icc p q ∩ Ioo 0 1, θ y ∈ Ioo (0 : ℝ) 1 ∧
      Complex.exp (b'.pos (N29_5Fin.lt (θ y))) = Complex.exp (b.pos (N29_5Fin.lt y)) := fun y hy =>
    inner (hm hy.1) (Complex.exp_ne_zero _) ((he y hy.1).trans (ex_mid hy.2))
  have ltc : ContinuousOn N29_5Fin.lt (Ioo (0 : ℝ) 1) := by
    intro x hx
    have h1 : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
    have h2 : x / (1 - x) ≠ 0 := div_ne_zero hx.1.ne' h1
    exact ((continuousAt_id.div (continuousAt_const.sub continuousAt_id) h1).log h2).continuousWithinAt
  have hS : IsPreconnected (Icc p q ∩ Ioo (0 : ℝ) 1) := (ordConnected_Icc.inter ordConnected_Ioo).isPreconnected
  have hrun : ∀ y ∈ Icc p q ∩ Ioo 0 1, lineArc b'.pos (θ y) = lineArc b.pos y := by
    intro y hy1
    have h := N29_5Fin.const_of_exp_one (d := fun y => b'.pos (N29_5Fin.lt (θ y)) - b.pos (N29_5Fin.lt y)) hS
      ((pb'.cont.comp_continuousOn (ltc.comp (hc.mono inter_subset_left) fun y hy => (mid y hy).1)).sub
        (pb.cont.comp_continuousOn (ltc.mono inter_subset_right)))
      (fun y hy => by rw [Complex.exp_sub, (mid y hy).2, div_self (Complex.exp_ne_zero _)]) hy1 hy
    have h2 : b'.pos (N29_5Fin.lt (θ y₀)) = b.pos (N29_5Fin.lt y₀) := by
      rw [N29_5Fin.lineArc_mid (mid _ hy).1, N29_5Fin.lineArc_mid hy.2] at hy'
      exact N29_5Fin.pk_injective hy'
    simp only [h2, sub_self, sub_eq_zero] at h
    rw [N29_5Fin.lineArc_mid (mid _ hy1).1, N29_5Fin.lineArc_mid hy1.2, h]
  have hall : ∀ y ∈ Icc p q, lineArc b'.pos (θ y) = lineArc b.pos y := by
    intro y hy1
    rcases N29_5Fin.Icc_cases (hI hy1) with h | h | h
    · have h2 := he y hy1
      rw [h, ex_zero] at h2
      rcases N29_5Fin.Icc_cases (hm hy1) with h3 | h3 | h3
      · rw [h3, h, N29_5Fin.lineArc_zero, N29_5Fin.lineArc_zero]
      · rw [← h, h3, ex_one] at h2
        exact absurd h2 (OnePoint.infty_ne_coe _)
      · rw [← h, ex_mid h3] at h2
        exact absurd (OnePoint.coe_injective h2) (Complex.exp_ne_zero _)
    · have h2 := he y hy1
      rw [h, ex_one] at h2
      rcases N29_5Fin.Icc_cases (hm hy1) with h3 | h3 | h3
      · rw [← h, h3, ex_zero] at h2
        exact absurd h2 (OnePoint.coe_ne_infty _)
      · rw [h3, h, N29_5Fin.lineArc_one, N29_5Fin.lineArc_one]
      · rw [← h, ex_mid h3] at h2
        exact absurd h2 (OnePoint.coe_ne_infty _)
    · exact hrun y ⟨hy1, h⟩
  refine ⟨hpq, hc.strictMonoOn_of_injOn_Icc hpq.le (by rw [h0, h1]; exact hpq') fun x hx y hy e => ?_, hc, h0, h1, hall⟩
  exact N29_5Fin.lineArc_injOn pb (hI hx) (hI hy) (by rw [← hall x hx, ← hall y hy, e])

/-- A piece of a packed line. -/
def arc (b : Passage) (s t : ℝ) : Curve := Curve.ofFun fun x => pt (lineArc b.pos (s + (t - s) * x))

/-- Pieces inside the common part are equal. -/
theorem Same.arc_eq {b b' : Passage} (hb' : b'.line) {p q p' q' : ℝ} {θ : ℝ → ℝ} (h : Same b b' p q p' q' θ)
    (hm : MapsTo θ (Icc p q) I) {s t : ℝ} (hs : s ∈ Icc p q) (ht : t ∈ Icc p q) (hst : s ≤ t) :
    arc b s t = arc b' (θ s) (θ t) := by
  have hJ : ∀ x ∈ Icc 0 (t - s), s + x ∈ Icc p q := fun x hx => ⟨by linarith [hs.1, hx.1], by linarith [ht.2, hx.2]⟩
  refine N11_1FinFin.upTo_clock (F := fun x => pt (lineArc b.pos (s + x))) (G := fun x => pt (lineArc b'.pos (θ s + x)))
    (φ := fun x => θ (s + x) - θ s) (sub_nonneg.2 hst) (by simp) (by simp) ?_ ?_ ?_ fun x hx => ?_
  · intro x hx y hy hxy
    exact sub_le_sub_right (h.mono.monotoneOn (hJ x hx) (hJ y hy) (by linarith)) _
  · exact (h.cont.comp (by fun_prop) hJ).sub continuousOn_const
  · refine (N77_2Fin.arc_cont (N77_2Fin.proper_of_line hb').1).comp (by fun_prop) fun x hx => ?_
    exact ⟨by linarith [(hm hs).1, hx.1], by linarith [(hm ht).2, hx.2]⟩
  · simp only [add_sub_cancel]
    rw [h.run _ (hJ x hx)]

end IGBlueprint.Lib.N77_5FinFst.Len
