import IGBlueprint.Lib.N27_2Chart
import IGBlueprint.Lib.N27_2Arms
import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N27_2Bank

/-! Incident sectors at a one-sided arrival. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N27_2

theorem local_inverse {g : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hc : Continuous g)
    (h0 : g 0 = 0) (hm : StrictMonoOn g (Icc (-r) r)) :
    ∃ G : ℝ → ℝ, Tendsto G (𝓝 0) (𝓝 0) ∧
      ∀ᶠ u in 𝓝 0, g (G u) = u ∧ (0 < u → 0 < G u) ∧ (u < 0 → G u < 0) := by
  let J := Icc (-r) r
  let G := Function.invFunOn g J
  have hz : (0 : ℝ) ∈ J := ⟨by linarith,hr.le⟩
  have hsub (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ r) :
      ∀ᶠ u in 𝓝 0, g (G u) = u ∧ G u ∈ Icc (-δ) δ := by
    have sub : Icc (-δ) δ ⊆ J := Icc_subset_Icc (neg_le_neg hδ') hδ'
    have le : -δ ≤ δ := by linarith
    have hl := hm (sub (left_mem_Icc.mpr le)) hz (by linarith)
    have hu := hm hz (sub (right_mem_Icc.mpr le)) hδ
    rw [h0] at hl hu
    filter_upwards [Icc_mem_nhds hl hu] with u h
    obtain ⟨v,hv,rfl⟩ := intermediate_value_Icc le hc.continuousOn h
    have he : G (g v) = v := hm.injOn.leftInvOn_invFunOn (sub hv)
    rw [he]
    exact ⟨rfl,hv⟩
  refine ⟨G,Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε hε
    filter_upwards [hsub _ (lt_min hr (half_pos hε)) (min_le_left r (ε/2))] with u hu
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hu.2.1,hu.2.2,min_le_right r (ε/2)]
  · filter_upwards [hsub r hr le_rfl] with u hu
    exact ⟨hu.1,fun h => (hm.lt_iff_lt hz hu.2).mp (by rwa [h0,hu.1]),
      fun h => (hm.lt_iff_lt hu.2 hz).mp (by rwa [h0,hu.1])⟩

theorem sector {e : Side} {a b : Passage} {s t : ℝ} (hp : a.pairedAt b s t)
    {F : Flattening} (hf : F.straight a s)
    (hb : ∀ᶠ u in 𝓝[<] t, 0 < F.height e b u) :
    ∃ (r : ℝ) (f : ℂ → ℂ) (L : ℂ → ℂ → ℝ) (x y : ℝ → ℝ),
      0 < r ∧ ContinuousOn f (closure (halfDisk r)) ∧ InjOn f (closure (halfDisk r)) ∧
      DifferentiableOn ℂ f (halfDisk r) ∧ PairLift (closure (halfDisk r)) f L ∧
      f 0 = a.pos s ∧ f 0 = b.pos t ∧
      Tendsto x (𝓝[>] s) (𝓝 0) ∧ Tendsto y (𝓝[<] t) (𝓝 0) ∧
      (∀ᶠ u in 𝓝[>] s, x u ∈ e.opp.ray ∧ f (x u) = a.pos u) ∧
      (∀ᶠ v in 𝓝[<] t, y v ∈ e.ray ∧ f (y v) = b.pos v) := by
  obtain ⟨p,d,hd,cp,ip,p0,pa,pb⟩ := arms hp hf hb
  obtain ⟨r,f,g,hr,cf,ij,df,cg,g0,mg,fg⟩ := chart hd cp ip
  obtain ⟨G,tG,eg⟩ := local_inverse hr cg g0 mg
  have ho : IsOpen (halfDisk r) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  have hv : Convex ℝ (halfDisk r) :=
    (convex_halfSpace_gt Complex.imLm.isLinear 0).inter (convex_ball _ _)
  have hi : (r/2 : ℝ) * Complex.I ∈ halfDisk r := by
    constructor
    · change 0 < ((↑(r/2 : ℝ) : ℂ) * Complex.I).im
      simpa using half_pos hr
    · rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (half_pos hr),Complex.norm_I,mul_one]
      linarith
  obtain ⟨L,hL⟩ := lift_convex ho hv hi cf ij df
  let w := fun (z u : ℝ) => -e.sign*(u-z)
  have tw (z : ℝ) : Tendsto (w z) (𝓝 z) (𝓝 0) := by
    have hh : Continuous (w z) := by unfold w; fun_prop
    simpa [w] using hh.tendsto z
  have f0 : f 0 = a.pos s := by simpa [g0,p0] using fg 0
  refine ⟨r,f,L,G ∘ w s,G ∘ w t,hr,cf,ij,df,hL,f0,f0.trans hp.2.2,
    (tG.comp (tw s)).mono_left nhdsWithin_le_nhds,
    (tG.comp (tw t)).mono_left nhdsWithin_le_nhds,?_,?_⟩
  · filter_upwards [((tw s).eventually eg).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu hus
    have hsu : s < u := hus
    refine ⟨?_,by rw [Function.comp_apply,fg,hu.1]; exact pa u hsu⟩
    change 0 < e.opp.sign * G (w s u)
    cases e <;> simp [Side.opp, Side.sign,w] at hu ⊢
    · exact hu.2.1 (by linarith)
    · exact hu.2.2 (by linarith)
  · filter_upwards [((tw t).eventually eg).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with v hv' hvt
    have hvt' : v < t := hvt
    refine ⟨?_,by rw [Function.comp_apply,fg,hv'.1]; exact pb v hvt'⟩
    change 0 < e.sign * G (w t v)
    cases e <;> simp [Side.sign,w] at hv' ⊢
    · exact hv'.2.2 (by linarith)
    · exact hv'.2.1 (by linarith)

end IGBlueprint.Lib.N27_2
