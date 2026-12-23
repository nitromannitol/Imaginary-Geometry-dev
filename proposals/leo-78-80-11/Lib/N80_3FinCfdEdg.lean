import IGBlueprint.Lib.N80_3FinCfdCov
import IGBlueprint.Lib.N80_3FinCfdRef
import IGBlueprint.Lib.N80_3FinClkMid

/-!
# Node 80.3, the field in the collar: the two means agree at the inner edge

`force_gap`: the gap of the marks in the disk is `x`. `strip_edge`: off the marks the mean of the cut has at the inner edge the value of the
reference mean at the point of the circle.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin.Cfd

open N77_4Cht (openStrip Equiv')
open Edg Clk Col

local notation "per" => N77_4Cht.period

variable {I : AnnularCut} {e : PlaneRay} {A L : ℂ → ℂ} {p : PairParameters}

theorem bdry_int (h : Uni I.modulus A) (hm : 1 ≤ I.modulus) (y : ℝ) (n : ℤ) :
    bdry I.modulus A (y + n * (2 * π)) = bdry I.modulus A y + n * (2 * π) := by
  have hp : Periodic (fun y => bdry I.modulus A y - y) (2 * π) := fun y => by
    show bdry I.modulus A (y + 2 * π) - (y + 2 * π) = _
    rw [h.bdry_add hm]; ring
  have h1 : bdry I.modulus A (y + n * (2 * π)) - (y + n * (2 * π)) = bdry I.modulus A y - y := hp.int_mul n y
  linarith

theorem unit_int (a : Arm I e A L) : ∃ k : ℤ, e.w I.time + bdry I.modulus A I.driver = k * (2 * π) := by
  obtain ⟨k, hk⟩ := exp_eq_one a.unit
  refine ⟨k, ?_⟩
  have := congrArg Complex.im hk
  simpa [N77_4Cht.period_im, N77_4Cht.period_re] using this

/-- The gap of the marks inside one turn. -/
theorem gap_mem (h : Uni I.modulus A) (hm : 1 ≤ I.modulus) {s : ℝ} (hs : s ∈ Ioo 0 (2 * π)) :
    bdry I.modulus A (I.driver + s) - bdry I.modulus A I.driver ∈ Ioo 0 (2 * π) := by
  have hmo := h.pre.strictMono hm
  have h1 := hmo (show I.driver < I.driver + s by linarith [hs.1])
  have h2 := hmo (show I.driver + s < I.driver + 2 * π by linarith [hs.2])
  rw [h.bdry_add hm] at h2
  exact ⟨by linarith, by linarith⟩

theorem force_gap (hI : I.marked) (hs : I.separated) (hm : 1 ≤ I.modulus) (a : Arm I e A L) {x : ℝ} (hx : x ∈ Ioo 0 fullTurn)
    (hf : readsForce I e x) : bdry I.modulus A I.force - bdry I.modulus A I.driver = x := by
  have h2π := Real.two_pi_pos
  have := near_edge hm I.force
  have h1 : exp (-((bdry I.modulus A I.force : ℂ) * Complex.I)) = cis (e.w I.time - x) := by
    refine tendsto_nhds_unique ((continuous_exp.tendsto _).comp (a.uni.pre.tendsto hm I.force).neg) (Tendsto.congr' ?_ hf)
    filter_upwards [self_mem_nhdsWithin] with w hw
    show _ = exp (-A w)
    rw [a.gq w hw, gq, (pt_Pl hI hw).1]
  obtain ⟨n, hn⟩ := cis_eq h1
  obtain ⟨k, hk⟩ := unit_int a
  have h3 := gap_mem a.uni hm (s := I.force - I.driver) hs
  rw [add_sub_cancel] at h3
  have h4 : bdry I.modulus A I.force - bdry I.modulus A I.driver = x + (-n - k : ℤ) * (2 * π) := by push_cast; linarith
  have hx1 := hx.1
  have hx2 : x < 2 * π := hx.2
  have h5 : (-n - k : ℤ) = 0 := by
    have h6 : ((-n - k : ℤ) : ℝ) < 1 := by
      by_contra h; rw [not_lt] at h; nlinarith [h3.2]
    have h7 : (-1 : ℝ) < ((-n - k : ℤ) : ℝ) := by
      by_contra h; rw [not_lt] at h; nlinarith [h3.1]
    have h6' : (-n - k : ℤ) < 1 := by exact_mod_cast h6
    have h7' : (-1 : ℤ) < (-n - k : ℤ) := by exact_mod_cast h7
    omega
  rw [h4, h5]; simp

theorem strip_edge (hp : p.good) (hI : I.marked) (hs : I.separated) (hm : 1 ≤ I.modulus) (a : Arm I e A L) {x : ℝ}
    (hx : x ∈ Ioo 0 fullTurn) (hf : readsForce I e x) {y : ℝ} (hy : ∀ j : ℤ, y ≠ I.driver + 2 * π * j ∧ y ≠ I.force + 2 * π * j) :
    Tendsto (stripMean p I e) (𝓝[openStrip I.modulus] ((y : ℂ) * Complex.I))
      (𝓝 ((refWord p.ρ (e.w I.time) x).harmonic p.q (refC p.q p.ρ) (exp (-((bdry I.modulus A y : ℂ) * Complex.I))))) := by
  set c : ℝ := e.w I.time + bdry I.modulus A I.driver with hc
  have h1 := N79_1PosSta.mean_left p hI hy
  have him : Tendsto (fun w : ℂ => w.im) (𝓝[openStrip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 y) := by
    have := (continuous_im.tendsto ((y : ℂ) * Complex.I)).mono_left (nhdsWithin_le_nhds (s := openStrip I.modulus))
    simpa using this
  have hA : Tendsto (fun w : ℂ => (A w).im) (𝓝[openStrip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 (bdry I.modulus A y)) := by
    have h := (continuous_im.tendsto _).comp (a.uni.pre.tendsto hm y)
    have e1 : ((bdry I.modulus A y : ℂ) * Complex.I).im = bdry I.modulus A y := by simp
    rw [e1] at h; exact h
  have hL : Tendsto (fun w : ℂ => (L w).im) (𝓝[openStrip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 0) := by
    have h := (continuous_im.tendsto _).comp (a.lim y)
    rw [ofReal_im] at h; exact h
  have h2 : Tendsto (stripMean p I e) (𝓝[openStrip I.modulus] ((y : ℂ) * Complex.I))
      (𝓝 (I.leftHeight p y + AnnularCut.γ p * y - AnnularCut.γ p * y + chi p.q * (π + 0) -
        AnnularCut.γ p * (-bdry I.modulus A y + c))) := by
    refine (((h1.sub (him.const_mul _)).add ((hL.const_add π).const_mul _)).sub ((hA.neg.add_const c).const_mul _)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    unfold stripMean
    rw [a.lift w hw, a.turn w hw, ← hc]
    simp
  convert! h2 using 2
  -- the values
  obtain ⟨s, hs0, hys⟩ := turn_split I.driver y
  set n : ℤ := ⌊(y - I.driver) / fullTurn⌋
  have hys' : y = I.driver + s + n * (2 * π) := by rw [hys]; unfold fullTurn; ring
  have hs1 : s ∈ Ioo 0 (2 * π) := ⟨lt_of_le_of_ne hs0.1 fun h => (hy n).1 (by rw [hys', ← h]; ring), hs0.2⟩
  have hs2 : s ≠ I.force - I.driver := fun h => (hy n).2 (by rw [hys', h]; ring)
  have hmo := a.uni.pre.strictMono hm
  have hg := force_gap hI hs hm a hx hf
  set σ := bdry I.modulus A (I.driver + s) - bdry I.modulus A I.driver with hσ
  have hb : bdry I.modulus A y = bdry I.modulus A I.driver + σ + n * (2 * π) := by
    rw [hys', bdry_int a.uni hm, hσ]; ring
  have hiff : σ < x ↔ s < I.force - I.driver := by
    rw [← hg, hσ, sub_lt_sub_iff_right, hmo.lt_iff_lt]
    constructor <;> intro h <;> linarith
  have hne : σ ≠ x := fun h => hs2 (by
    rw [← hg, hσ, sub_left_inj] at h
    linarith [hmo.injective h])
  have hz : exp (-((bdry I.modulus A y : ℂ) * Complex.I)) = cis (e.w I.time - σ - n * (2 * π)) := by
    have e1 : ((e.w I.time - σ - n * (2 * π) : ℝ) : ℂ) * Complex.I = (c : ℂ) * Complex.I + -((bdry I.modulus A y : ℂ) * Complex.I) := by
      rw [hb, hc]; push_cast; ring
    rw [cis, e1, exp_add, a.unit, one_mul]
  have hl := left_eq p I hs1 n
  rw [← hys'] at hl
  rw [hz, ref_cis (σ := σ) hp (gap_mem a.uni hm hs1) hx hne n, hl, hb, hc]
  by_cases h : s < I.force - I.driver
  · rw [ite_eq_left h, ite_eq_left (hiff.2 h)]; ring
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.1 h')]; ring

end IGBlueprint.Lib.N80_3Fin.Cfd
