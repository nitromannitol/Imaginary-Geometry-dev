import IGBlueprint.Lib.N65_4FinFlk
import IGBlueprint.Lib.N67_1FinSam

/-!
# Node 66.1, `ReadStep`: the chart at a landing is injective on the bank side

`no_two_loc`: `N65_4Fin.no_two` for a stem of which only the last piece is known. The points between are close to the end of the stem, and the piece starts
further away. The proof is adapted from `N65_4Fin.no_two`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.WangWu
open InteractingSLE.Foundations.ThetaCurve (subset_jordanIn_or_subset_jordanOut subset_jordanOut_of_not_isBounded closure_jordanOut)
open LQGMetric.JordanMap (IsJordanCurve)
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N64_8Fin (ht ac under above ac_cont ac_zero ac_one ac_H ac_im ac_inj ac_of under_conn ht_le above_conn)
open QuantumZipper (Hbar)

theorem no_two_loc {f : ℂ → ℂ} {θ : ℂ → ℝ} {q : ℝ → ℂ} {x y : ℝ} {y₀ : ℂ} {ρ : ℝ} (hf : Plate f θ) (hqc : ContinuousOn q (Icc 0 1)) (hqi : InjOn q (Icc 0 1))
    (hq0 : ρ ≤ ‖q 0 - y₀‖) (hball : ∀ s ∈ Icc (0 : ℝ) 1, f (ac x y s) ∈ ball y₀ ρ) (hq1 : q 1 = f 0) (hoff : ∀ z ∈ H, f z ∉ q '' Icc 0 1) (hbd : ∀ t : ℝ, t ∈ Ioo x y → f t ∈ q '' Icc 0 1 ∨ (f t).im = 0)
    (hxy : x < y) (h0 : (0 : ℝ) ∉ Ioo x y) (hx : f x ∈ q '' Icc 0 1) (e : f x = f y) : False := by
  have fb : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ (f z).im := fun z hz => hf.maps hz
  have fo : IsOpen (f '' H) := N24_3Fin.isOpen_image N1_1.isOpen_H hf.hol hf.inj
  have fx : f x ∉ f '' H := by rintro ⟨z, hz, h⟩; exact hoff z hz (h ▸ hx)
  set J := (fun s => f (ac x y s)) '' Icc 0 1 with hJd
  have hJ : IsJordanCurve J := by
    refine N74_1Jordan.jordan_of_loop (hf.cont.comp ac_cont.continuousOn fun s hs => ac_im hxy hs) (fun s hs s' hs' es => ?_) (by simpa only [ac_zero, ac_one] using e)
    rcases hs.1.eq_or_lt with h1 | h1 <;> rcases hs'.1.eq_or_lt with h2 | h2
    · rw [← h1, ← h2]
    · rw [← h1] at es; simp only [ac_zero] at es
      exact absurd ⟨_, ac_H hxy ⟨h2, hs'.2⟩, es.symm⟩ fx
    · rw [← h2] at es; simp only [ac_zero] at es
      exact absurd ⟨_, ac_H hxy ⟨h1, hs.2⟩, es⟩ fx
    · exact ac_inj hxy (hf.inj (ac_H hxy ⟨h1, hs.2⟩) (ac_H hxy ⟨h2, hs'.2⟩) es)
  have f_on : ∀ s ∈ Icc (0:ℝ) 1, s ∈ Ioo (0:ℝ) 1 ∨ f (ac x y s) = f x := fun s hs => by
    rcases hs.1.eq_or_lt with h1 | h1
    · right; rw [← h1, ac_zero]
    rcases hs.2.eq_or_lt with h2 | h2
    · right; rw [h2, ac_one, e]
    · exact Or.inl ⟨h1, h2⟩
  obtain ⟨o1, c1, b1, n1, o2, c2, b2, -, -⟩ := JordanSides hJ
  have hcl : closure (jordanIn J) = jordanIn J ∪ J := by rw [closure_eq_self_union_frontier, frontier_jordanIn hJ]
  have hd := disjoint_jordanIn_jordanOut J
  have hJi : ∀ w ∈ J, 0 ≤ w.im := by rintro _ ⟨s, hs, rfl⟩; exact fb _ (ac_im hxy hs)
  -- the stem meets the curve at one point only
  have hJq : ∀ w ∈ J, w ∈ q '' Icc 0 1 → w = f x := by
    rintro _ ⟨s, hs, rfl⟩ hw
    exact (f_on s hs).resolve_left fun h1 => hoff _ (ac_H hxy h1) hw
  -- the lower half-plane is outside
  have hlow : {w : ℂ | w.im < 0} ⊆ jordanOut J := by
    refine subset_jordanOut_of_not_isBounded (convex_halfSpace_lt Complex.imLm.isLinear _).isPreconnected (fun w hw hwJ => not_lt.2 (hJi w hwJ) hw) fun hb => ?_
    obtain ⟨M, hM⟩ := hb.subset_closedBall 0
    have h1 : (⟨0, -(|M| + 1)⟩ : ℂ) ∈ closedBall (0:ℂ) M := hM (show -(|M| + 1) < 0 by linarith [abs_nonneg M])
    have h2 := (Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 h1)
    rw [abs_neg, abs_of_pos (by positivity)] at h2
    linarith [le_abs_self M]
  have hH : jordanIn J ⊆ H := by
    have h1 : jordanIn J ⊆ {w : ℂ | 0 ≤ w.im} := fun w hw => by
      by_contra hn; exact disjoint_left.1 hd hw (hlow (show w.im < 0 from not_le.1 hn))
    have h2 := interior_mono h1
    rw [o1.interior_eq, Complex.interior_setOfPred_le_im] at h2
    exact h2
  have hJoff : ∀ z ∈ H, z.im ≠ ht x y z.re → f z ∉ J := fun z hz hne => by
    rintro ⟨s, hs, e'⟩
    rcases f_on s hs with h1 | h1
    · have h2 := hf.inj (ac_H hxy h1) hz e'
      rw [← h2] at hne; exact hne rfl
    · exact fx ⟨z, hz, e'.symm.trans h1⟩
  -- the start of the stem is outside
  have hstart : q 0 ∈ jordanOut J := by
    set w := q 0 - y₀ with hw
    have hw0 : 0 < ‖w‖ := by
      obtain ⟨p, hp⟩ : J.Nonempty := ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
      obtain ⟨s, hs, rfl⟩ := hp
      exact (pos_of_mem_ball (hball s hs)).trans_le hq0
    set P : Set ℂ := {z | ‖w‖ ^ 2 ≤ w.re * (z - y₀).re + w.im * (z - y₀).im} with hP
    have hPc : Convex ℝ P := by
      intro a ha b hb s t hs ht hst
      simp only [hP, mem_ofPred_eq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at ha hb ⊢
      have e1 : w.re * (s * a.re + t * b.re - y₀.re) + w.im * (s * a.im + t * b.im - y₀.im) =
          s * (w.re * (a.re - y₀.re) + w.im * (a.im - y₀.im)) + t * (w.re * (b.re - y₀.re) + w.im * (b.im - y₀.im)) := by
        have : t = 1 - s := by linarith
        subst this; ring
      rw [e1]
      calc ‖w‖ ^ 2 = s * ‖w‖ ^ 2 + t * ‖w‖ ^ 2 := by rw [← add_mul, hst, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb ht)
    have hsq : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hmem : ∀ t : ℝ, 1 ≤ t → y₀ + (t : ℂ) * w ∈ P := fun t ht => by
      show ‖w‖ ^ 2 ≤ w.re * (y₀ + (t : ℂ) * w - y₀).re + w.im * (y₀ + (t : ℂ) * w - y₀).im
      rw [add_sub_cancel_left, Complex.re_ofReal_mul, Complex.im_ofReal_mul, show w.re * (t * w.re) + w.im * (t * w.im) = t * ‖w‖ ^ 2 by rw [hsq]; ring]
      nlinarith [sq_nonneg ‖w‖]
    have hsub : P ⊆ jordanOut J := by
      refine subset_jordanOut_of_not_isBounded hPc.isPreconnected (fun z hz hzJ => ?_) fun hb => ?_
      · obtain ⟨s, hs, rfl⟩ := hzJ
        have h1 := mem_ball_iff_norm.1 (hball s hs)
        have h2 : ‖w‖ ^ 2 ≤ w.re * (f (ac x y s) - y₀).re + w.im * (f (ac x y s) - y₀).im := hz
        have h3 : w.re * (f (ac x y s) - y₀).re + w.im * (f (ac x y s) - y₀).im ≤ ‖w‖ * ‖f (ac x y s) - y₀‖ := by
          have h4 := Complex.re_le_norm ((starRingEnd ℂ w) * (f (ac x y s) - y₀))
          rw [norm_mul, Complex.norm_conj, Complex.mul_re, Complex.conj_re, Complex.conj_im] at h4
          linarith
        have h5 : ‖w‖ * ‖f (ac x y s) - y₀‖ < ‖w‖ * ‖w‖ := mul_lt_mul_of_pos_left (h1.trans_le hq0) hw0
        nlinarith
      · obtain ⟨M, hM⟩ := hb.subset_closedBall y₀
        have h1 := mem_closedBall_iff_norm.1 (hM (hmem ((|M| + 1) / ‖w‖ + 1) (le_add_of_nonneg_left (by positivity))))
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), add_mul, div_mul_cancel₀ _ hw0.ne'] at h1
        linarith [le_abs_self M]
    have := hsub (hmem 1 le_rfl)
    rwa [Complex.ofReal_one, one_mul, hw, add_sub_cancel] at this
  -- above the arc
  have hup : f '' above x y ⊆ jordanOut J := by
    refine subset_jordanOut_of_not_isBounded (above_conn.image _ (hf.cont.mono fun z hz => le_of_lt hz.1)) ?_ fun hb => ?_
    · rintro _ ⟨z, hz, rfl⟩; exact hJoff z hz.1 hz.2.ne'
    · obtain ⟨M', hM'⟩ := hb.subset_closedBall 0
      have h1 := hf.far.eventually (eventually_gt_atTop M')
      rw [eventually_inf_principal] at h1
      obtain ⟨M, -, h2⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h1
      set R := |M| + (y - x) ^ 2 / 4 + 1 with hR
      have hR0 : 0 < R := by positivity
      have h3 : (⟨0, R⟩ : ℂ) ∈ above x y := ⟨hR0, (ht_le _).trans_lt (by show _ < R; linarith [abs_nonneg M])⟩
      have h4 := Complex.abs_im_le_norm (⟨0, R⟩ : ℂ)
      rw [abs_of_pos (show 0 < (⟨0, R⟩ : ℂ).im from hR0)] at h4
      have h5 : R ≤ ‖(⟨0, R⟩ : ℂ)‖ := h4
      have h6 := h2 (x := (⟨0, R⟩ : ℂ)) (show M ≤ _ by linarith [le_abs_self M, sq_nonneg (y - x)]) hR0.le
      exact absurd (mem_closedBall_zero_iff.1 (hM' (mem_image_of_mem f h3))) (not_le.2 h6)
  -- below the arc
  have hdn : f '' under x y ⊆ jordanIn J := by
    have h1 : f (ac x y (1/2)) ∈ J := ⟨1/2, by constructor <;> norm_num, rfl⟩
    obtain ⟨w, ⟨z, hz, rfl⟩, hwi⟩ := mem_closure_iff_nhds.1 (mem_closure_jordanIn hJ h1) _
      (fo.mem_nhds (mem_image_of_mem f (ac_H hxy (s := 1/2) (by constructor <;> norm_num))))
    have h2 : z ∈ under x y := by
      rcases lt_trichotomy z.im (ht x y z.re) with h3 | h3 | h3
      · exact ⟨hz, h3⟩
      · obtain ⟨s, hs, rfl⟩ := ac_of hxy hz h3
        exact absurd ⟨s, Ioo_subset_Icc_self hs, rfl⟩ hwi.1
      · exact (disjoint_left.1 hd hwi (hup ⟨z, ⟨hz, h3⟩, rfl⟩)).elim
    rcases subset_jordanIn_or_subset_jordanOut hJ (under_conn.image _ (hf.cont.mono fun z hz => le_of_lt hz.1)) (by
      rintro _ ⟨z, hz, rfl⟩; exact hJoff z hz.1 hz.2.ne) with h3 | h3
    · exact h3
    · exact (disjoint_left.1 hd hwi (h3 ⟨z, h2, rfl⟩)).elim
  -- a boundary value which is not the end
  have hn := QuantumZipper.CA.Car.not_forall_eq_const_Ioo hf.hol hf.inj (fun _ _ => rfl) hf.cont hxy (f x)
  push Not at hn
  obtain ⟨t, ht', hne⟩ := hn
  have hre : ∀ t : ℝ, (t : ℂ) ∈ Hbar := N59_1Fin.real_mem
  have hin : f t ∈ jordanIn J := by
    have h1 : (t : ℂ) ∈ closure (under x y) := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      have hp : 0 < ht x y t := mul_pos (sub_pos.2 ht'.1) (sub_pos.2 ht'.2)
      refine ⟨⟨t, min (ε / 2) (ht x y t / 2)⟩, ⟨lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by show _ < ht x y t; linarith)⟩, ?_⟩
      rw [dist_comm, dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_self, abs_zero, sub_zero, zero_add]
      rw [abs_of_pos (lt_min (by linarith) (by linarith))]
      exact (min_le_left _ _).trans_lt (by linarith)
    have h2 : f t ∈ closure (f '' under x y) := ((hf.cont t (hre t)).mono fun z hz => le_of_lt hz.1).mem_closure_image h1
    have h3 := closure_mono hdn h2
    rw [hcl] at h3
    refine h3.resolve_right fun hm => ?_
    rcases hbd t ht' with h4 | h4
    · exact hne (hJq _ hm h4)
    · obtain ⟨s, hs, e'⟩ := hm
      rcases f_on s hs with h5 | h5
      · have h6 : 0 < (f (ac x y s)).im := hf.up (ac_H hxy h5)
        rw [show f (ac x y s) = f t from e', h4] at h6; exact lt_irrefl _ h6
      · exact hne (e'.symm.trans h5)
  -- the tip is a limit of points above the arc
  have htip : f 0 ∉ jordanIn J := fun hi => by
    have h1 : (0 : ℂ) ∈ closure (above x y) := by
      refine Metric.mem_closure_iff.2 fun ε hε => ⟨⟨0, ε / 2⟩, ⟨show (0:ℝ) < ε / 2 by linarith, ?_⟩, ?_⟩
      · show ht x y 0 < ε / 2
        refine lt_of_le_of_lt ?_ (by linarith : (0:ℝ) < ε / 2)
        unfold ht
        by_contra hc
        rw [not_le] at hc
        refine h0 ?_
        rcases mul_pos_iff.1 hc with h | h
        · exact ⟨by linarith [h.1], by linarith [h.2]⟩
        · linarith [h.1, h.2]
      · rw [dist_comm, dist_eq_norm, sub_zero]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
        simp only [abs_zero, zero_add]
        rw [abs_of_pos (by linarith)]; linarith
    have h2 : f 0 ∈ closure (f '' above x y) :=
      ((hf.cont 0 (by simpa using hre 0)).mono fun z hz => le_of_lt hz.1).mem_closure_image h1
    have h3 := closure_mono hup h2
    rw [closure_jordanOut hJ] at h3
    exact h3.elim (fun h => disjoint_left.1 hd hi h) fun h => hi.1 h
  -- the stem
  obtain ⟨u, hu, eu⟩ := hx
  obtain ⟨v, hv, ev⟩ := (hbd t ht').resolve_right fun h => by
    have h1 : 0 < (f t).im := hH hin
    rw [h] at h1; exact lt_irrefl _ h1
  have hside : ∀ a b : ℝ, Icc a b ⊆ Icc 0 1 → u ∉ Icc a b → v ∈ Icc a b → q '' Icc a b ⊆ jordanIn J := fun a b hs hu' hv' => by
    rcases subset_jordanIn_or_subset_jordanOut hJ (isPreconnected_Icc.image _ (hqc.mono hs)) (by
      rintro _ ⟨w, hw, rfl⟩ hm
      have h1 := hJq _ hm ⟨w, hs hw, rfl⟩
      exact hu' (hqi (hs hw) hu (h1.trans eu.symm) ▸ hw)) with h | h
    · exact h
    · exact (disjoint_left.1 hd hin (h ⟨v, hv', ev⟩)).elim
  rcases lt_trichotomy v u with h | h | h
  · exact disjoint_left.1 hd (hside 0 v (Icc_subset_Icc_right hv.2) (fun h' => absurd h'.2 (not_le.2 h)) ⟨hv.1, le_rfl⟩ ⟨0, ⟨le_rfl, hv.1⟩, rfl⟩) hstart
  · rw [h, eu] at ev; exact hne ev.symm
  · have h1 := hside v 1 (Icc_subset_Icc_left hv.1) (fun h' => absurd h'.1 (not_le.2 h)) ⟨le_rfl, hv.2⟩ ⟨1, ⟨hv.2, le_rfl⟩, rfl⟩
    rw [hq1] at h1; exact htip h1

end IGBlueprint.Lib.N66_1Fin
