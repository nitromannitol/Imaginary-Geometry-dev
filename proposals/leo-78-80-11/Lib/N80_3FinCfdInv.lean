import IGBlueprint.Lib.N80_3FinCfdLog
import IGBlueprint.Lib.N80_3FinEdgLift

/-!
# Node 80.3, the field in the collar: the inverse map

`exists_inverse`: if a map `A` of the edge lemma covers a strip of width `l ≥ 1`, its inverse is a map of the edge lemma on that strip.
`inverse_bounds`: the bounds of the argument of `A'` and of the height, read at the inverse; they depend only on `l` and the distance to its far edge.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin.Cfd

open N77_4Cht (openStrip Equiv')
open Edg

local notation "per" => N77_4Cht.period

variable {m l : ℝ} {A F : ℂ → ℂ}

theorem bdry_surj (h : Uni m A) (hm : 1 ≤ m) (η : ℝ) : ∃ y, bdry m A y = η := by
  have hE := one_pos.trans_le one_le_edgeC
  have hc := (h.pre.differentiable hm).continuous
  set R := edgeC * |η - bdry m A 0| with hR
  have hR0 : 0 ≤ R := by positivity
  have h1 := ((h.edge_lemma hm).1 0 R hR0).1
  have h2 := ((h.edge_lemma hm).1 (-R) 0 (by linarith)).1
  have h3 : R / edgeC = |η - bdry m A 0| := by rw [hR]; field_simp
  rw [sub_zero, h3] at h1
  rw [sub_neg_eq_add, zero_add, h3] at h2
  obtain ⟨y, -, hy⟩ := intermediate_value_Icc (show -R ≤ R by linarith) hc.continuousOn
    (show η ∈ Icc (bdry m A (-R)) (bdry m A R) from
      ⟨by linarith [neg_abs_le (η - bdry m A 0)], by linarith [le_abs_self (η - bdry m A 0)]⟩)
  exact ⟨y, hy⟩

/-- The height minus the height of the point oscillates by at most one turn. -/
theorem osc (h : Uni m F) (hm : 1 ≤ m) (y y₀ : ℝ) : |bdry m F y - y - (bdry m F y₀ - y₀)| ≤ 2 * π := by
  have h2π := Real.two_pi_pos
  have hp : Periodic (fun y => bdry m F y - y) (2 * π) := fun y => by
    show bdry m F (y + 2 * π) - (y + 2 * π) = _
    rw [h.bdry_add hm]; ring
  obtain ⟨y', hy', e⟩ := hp.exists_mem_Ico h2π y y₀
  have e' : bdry m F y - y = bdry m F y' - y' := e
  have hmo := (h.pre.strictMono hm).monotone
  have h1 := hmo hy'.1
  have h2 := hmo hy'.2.le
  rw [h.bdry_add hm] at h2
  rw [e', abs_le]
  constructor <;> linarith [hy'.1, hy'.2]

theorem exists_inverse (h : Uni m A) (hm : 1 ≤ m) (hl : 1 ≤ l) (hc : ∀ ζ ∈ openStrip l, ∃ w ∈ openStrip m, A w = ζ) :
    ∃ F : ℂ → ℂ, Uni l F ∧ (∀ ζ ∈ openStrip l, F ζ ∈ openStrip m ∧ A (F ζ) = ζ) ∧ (∀ w ∈ openStrip m, F (A w) = w) ∧
      (∀ y : ℝ, bdry l F (bdry m A y) = y) ∧
      ∀ y : ℝ, Tendsto F (𝓝[openStrip l] ((bdry m A y : ℂ) * I)) (𝓝[openStrip m] ((y : ℂ) * I)) := by
  set F := invFunOn A (openStrip m) with hF
  have h1 : ∀ ζ ∈ openStrip l, F ζ ∈ openStrip m ∧ A (F ζ) = ζ := fun ζ hζ => ⟨invFunOn_mem (hc ζ hζ), invFunOn_eq (hc ζ hζ)⟩
  have h2 : ∀ w ∈ openStrip m, F (A w) = w := fun w hw => h.inj.leftInvOn_invFunOn hw
  have h3 : ∀ y : ℝ, Tendsto F (𝓝[openStrip l] ((bdry m A y : ℂ) * I)) (𝓝[openStrip m] ((y : ℂ) * I)) := by
    intro y
    refine tendsto_nhdsWithin_iff.2 ⟨Metric.tendsto_nhds.2 fun ε hε => ?_, ?_⟩
    · obtain ⟨δ, hδ, hs⟩ := h.pre.local_surj hm y hε
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)] with v hv hv'
      obtain ⟨w, hw, hw', e⟩ := hs v hv.1 (mem_ball_iff_norm.1 hv')
      rw [← e, h2 w hw, dist_eq_norm]; exact hw'
    · filter_upwards [self_mem_nhdsWithin] with v hv using (h1 v hv).1
  have hU : Uni l F := by
    refine ⟨?_, fun ζ hζ => ?_, fun ζ hζ ζ' hζ' e => ?_, fun ζ hζ => (h1 ζ hζ).1.1, fun η => ?_⟩
    · have := SmallGammaGeodesics.CC.differentiableOn_leftInv (isOpen_strip m) h.dif h.inj (ψ := F) h2
      exact this.mono fun ζ hζ => ⟨_, (h1 ζ hζ).1, (h1 ζ hζ).2⟩
    · obtain ⟨h4, h5⟩ := h1 ζ hζ
      have h6 := h.equi _ h4
      rw [h5] at h6
      rw [← h6]
      exact h2 _ (by simpa using strip_add 1 h4)
    · rw [← (h1 ζ hζ).2, e, (h1 ζ' hζ').2]
    · obtain ⟨y, rfl⟩ := bdry_surj h hm η
      have := (continuous_re.tendsto _).comp ((h3 y).mono_right nhdsWithin_le_nhds)
      simp only [re_ofReal_mul, I_re, mul_zero] at this
      exact this
  refine ⟨F, hU, h1, h2, fun y => ?_, h3⟩
  have := near_edge hl (bdry m A y)
  have h4 := tendsto_nhds_unique (hU.pre.tendsto hl (bdry m A y)) ((h3 y).mono_right nhdsWithin_le_nhds)
  simpa using congrArg Complex.im h4

/-- **The bounds at the inverse.** -/
theorem inverse_bounds (h : Uni m A) (hm : 1 ≤ m) (hl : 1 ≤ l) (hU : Uni l F)
    (h1 : ∀ ζ ∈ openStrip l, F ζ ∈ openStrip m ∧ A (F ζ) = ζ) (h3 : ∀ y : ℝ, bdry l F (bdry m A y) = y)
    (h4 : ∀ y : ℝ, Tendsto F (𝓝[openStrip l] ((bdry m A y : ℂ) * I)) (𝓝[openStrip m] ((y : ℂ) * I)))
    {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (openStrip m)) (hLe : ∀ w ∈ openStrip m, exp (L w) = deriv A w)
    (hLl : ∀ y : ℝ, Tendsto L (𝓝[openStrip m] ((y : ℂ) * I)) (𝓝 (Real.log (deriv (bdry m A) y) : ℂ)))
    {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) {ζ : ℂ} (h0 : 0 < ζ.re) (h0' : ζ.re ≤ l - δ) :
    |(L (F ζ)).im| ≤ 4 / δ * l ∧ ∀ d : ℝ, |ζ.im - (F ζ).im - (bdry m A d - d)| ≤ mapC l δ * l + 2 * π := by
  obtain ⟨M, hM, hMe, hMl⟩ := exists_turn hU hl
  have hz : ζ ∈ openStrip l := ⟨h0, by linarith⟩
  constructor
  · obtain ⟨k, hk⟩ := log_const hl (c := fun ζ => L (F ζ) + M ζ) ((hL.comp hU.dif fun ζ hζ => (h1 ζ hζ).1).add hM) fun ζ hζ => by
      have hn := (isOpen_strip l).mem_nhds hζ
      have h5 : HasDerivAt F (deriv F ζ) ζ := (hU.dif.differentiableAt hn).hasDerivAt
      have h6 : HasDerivAt A (deriv A (F ζ)) (F ζ) := (h.dif.differentiableAt ((isOpen_strip m).mem_nhds (h1 ζ hζ).1)).hasDerivAt
      rw [exp_add, hLe _ (h1 ζ hζ).1, hMe ζ hζ]
      refine (h6.comp ζ h5).unique ((hasDerivAt_id ζ).congr_of_eventuallyEq ?_)
      filter_upwards [hn] with z hz using (h1 z hz).2
    have := near_edge hl (bdry m A 0)
    have h5 := ((hLl 0).comp (h4 0)).add (hMl (bdry m A 0))
    have h6 : Tendsto (fun ζ => L (F ζ) + M ζ) (𝓝[openStrip l] ((bdry m A 0 : ℂ) * I)) (𝓝 (k * per)) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using (hk z hz).symm)
    have h7 := congrArg Complex.im (tendsto_nhds_unique h5 h6)
    have h8 : ((k : ℂ) * per).im = 0 := by rw [← h7]; simp
    have h9 := congrArg Complex.im (hk ζ hz)
    rw [h8] at h9
    have h10 := (abs_im_le_norm _).trans (turn_bound hU hl hM hMe hMl hδ hδ2 h0 h0')
    rw [sub_im, ofReal_im, sub_zero] at h10
    have h11 : (L (F ζ)).im = -(M ζ).im := by simp only [add_im] at h9; linarith
    rwa [h11, abs_neg]
  · intro d
    have h5 := (abs_im_le_norm _).trans (map_bound hU hl hδ hδ2 h0 h0')
    have h6 := osc hU hl ζ.im (bdry m A d)
    rw [h3] at h6
    simp only [sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at h5
    have h7 := abs_le.1 h5
    have h8 := abs_le.1 h6
    rw [abs_le]
    constructor <;> linarith [h7.1, h7.2, h8.1, h8.2]

end IGBlueprint.Lib.N80_3Fin.Cfd
