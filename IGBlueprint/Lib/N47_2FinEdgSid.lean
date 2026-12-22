import IGBlueprint.Lib.N47_2FinEdgReg
import IGBlueprint.Lib.N47_2FinPas
import IGBlueprint.Lib.N14_1Between

/-!
# Node 47.2: the side of an arc on two nested regions

* `bank_order`: a chart of a region runs along its bank as the arc does.
* `same_side`: if a bank of a region is on a bank of a larger region, and both arcs run in the same direction, then the two banks are on
  the same side. The transition of the charts maps the upper half-plane into itself, so it is increasing on the real line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N14_1 (rayFun rayFun_lt continuousOn_rayFun)

local notation "I" => unitInterval

variable {f h : SphereMap} {U W : Region} {a b c : Curve} {s s' : Side}

theorem mem0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
theorem mem1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩

theorem prec_iff (hc : c.Simple) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) : c.precedes (c.run u) (c.run v) ↔ u ≤ v := by
  unfold Curve.precedes
  rw [N15_1.firstTime_run hc hu, N15_1.firstTime_run hc hv]
  simp only [run_mem c hu, run_mem c hv, true_and]

theorem sign_ray {u : ℝ} (hu : 0 < u) : s.sign * u ∈ s.ray := by
  cases s <;> simpa [Side.ray, Side.sign] using hu

theorem ray_sign {t : ℝ} (ht : t ∈ s.ray) : ∃ u, 0 < u ∧ s.sign * u = t := by
  refine ⟨s.sign * t, ht, ?_⟩
  cases s <;> simp [Side.sign]

theorem real_cl (t : ℝ) : realPt t ∈ closure half := N9_8.realPt_mem_closure_half t

/-- **A chart runs along its bank as the arc does.** -/
theorem bank_order (ha : a.Simple) (hf : StripChart f U a.start a.finish) (hb : bank f s = a.openTrace) :
    ∃ θ : ℝ → ℝ, StrictMonoOn θ (Ioi 0) ∧ ∀ u, 0 < u → θ u ∈ Ioo (0 : ℝ) 1 ∧ a.run (θ u) = f (realPt (s.sign * u)) := by
  have h0 : ∀ u : ℝ, 0 < u → ∃ t ∈ Ioo (0 : ℝ) 1, a.run t = f (realPt (s.sign * u)) := fun u hu => by
    have : f (realPt (s.sign * u)) ∈ a.openTrace := hb ▸ ⟨_, ⟨_, sign_ray hu, rfl⟩, rfl⟩
    exact this
  have hr : ∀ u : ℝ, 0 < u → u / (1 + u) ∈ I ∧ rayFun s (u / (1 + u)) = realPt (s.sign * u) := fun u hu => by
    have h1 : 0 < 1 + u := by linarith
    have h2 : u / (1 + u) < 1 := (div_lt_one h1).2 (by linarith)
    refine ⟨⟨by positivity, h2.le⟩, ?_⟩
    rw [rayFun_lt s h2]
    congr 1
    field_simp
    ring
  have hrc : ∀ t ∈ I, rayFun s t ∈ closure half := fun t ht => by
    rcases ht.2.lt_or_eq with h | h
    · rw [rayFun_lt s h]; exact real_cl _
    · rw [h]; simp only [rayFun, lt_irrefl, ite_false]; exact N17_2Chart.pole_mem
  have hri : InjOn (rayFun s) I := fun u hu v hv e =>
    congrArg Subtype.val (N14_1.injective_rayRaw s (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) e)
  have hγc : ContinuousOn (f ∘ rayFun s) I := hf.1.1.2.comp (continuousOn_rayFun s) hrc
  have hγi : InjOn (f ∘ rayFun s) I := hf.2.comp hri hrc
  have e0 : rayFun s 0 = pt 0 := by rw [rayFun_lt s zero_lt_one]; simp [realPt]
  have e1 : rayFun s 1 = pole := by simp [rayFun]
  have hγ0 : (f ∘ rayFun s) 0 = a.run 0 := by
    show f (rayFun s 0) = _
    rw [e0, hf.1.2.1]; rfl
  have himg : (f ∘ rayFun s) '' I = a.trace := by
    rw [trace_ends a, ← hb]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases ht.1.eq_or_lt with h | h
      · left; rw [← h]; exact hγ0
      rcases ht.2.eq_or_lt with h' | h'
      · right; left; rw [h']; show f (rayFun s 1) = _; rw [e1, hf.1.2.2]
      · right; right
        refine ⟨_, ⟨s.sign * (t / (1 - t)), sign_ray (div_pos h (by linarith)), rfl⟩, ?_⟩
        show _ = f (rayFun s t)
        rw [rayFun_lt s h', mul_div_assoc]
    · rintro (rfl | rfl | ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
      · exact ⟨0, mem0, hγ0⟩
      · refine ⟨1, mem1, ?_⟩; show f (rayFun s 1) = _; rw [e1, hf.1.2.2]
      · obtain ⟨u, hu, rfl⟩ := ray_sign ht
        exact ⟨_, (hr u hu).1, congrArg f (hr u hu).2⟩
  choose! θ h1 h2 using h0
  refine ⟨θ, fun u hu v hv huv => ?_, fun u hu => ⟨h1 u hu, h2 u hu⟩⟩
  have h3 : u / (1 + u) < v / (1 + v) := by
    have hu' : (0 : ℝ) < u := hu
    have hv' : (0 : ℝ) < v := hv
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
  have h4 := (N15_7Fin.arc_between ha hγc hγi hγ0 himg (hr u hu).1 (hr v hv).1 h3).1
  have h5 : a.precedes (a.run (θ u)) (a.run (θ v)) := by
    rw [h2 u hu, h2 v hv, ← (hr u hu).2, ← (hr v hv).2]; exact h4
  refine ((prec_iff ha (Ioo_subset_Icc_self (h1 u hu)) (Ioo_subset_Icc_self (h1 v hv))).1 h5).lt_of_ne fun e => huv.ne ?_
  have h6 : f (realPt (s.sign * u)) = f (realPt (s.sign * v)) := by rw [← h2 u hu, ← h2 v hv, e]
  have h7 : s.sign * u = s.sign * v := by
    have := hf.2 (real_cl _) (real_cl _) h6
    exact_mod_cast OnePoint.coe_injective this
  exact mul_left_cancel₀ (by cases s <;> simp [Side.sign]) h7

/-- The transition of two charts of nested regions. -/
theorem same_side_core (ha : a.Simple) (hb : b.Simple) (hf : StripChart f U a.start a.finish) (hfa : bank f s = a.openTrace)
    (hh : StripChart h W b.start b.finish) (hhb : bank h s' = b.openTrace) (hUW : U ⊆ W) (hp : pole ∉ W)
    (hab : a.openTrace ⊆ b.openTrace) (hfin : ∀ z : ℂ, 0 ≤ z.im → f (pt z) ≠ b.finish)
    (ho : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, u < v → b.precedes (a.run u) (a.run v)) : s = s' := by
  have hhs := N38_1Fin.frontier_strip hh
  have hfs := N38_1Fin.frontier_strip hf
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  set J := InverseOn h (closure half) with hJ
  have hin : ∀ q ∈ closure half, f q ∈ h '' closure half := fun q hq =>
    hhs.2.1 ▸ closure_mono hUW (hfs.2.1 ▸ mem_image_of_mem f hq)
  have hF : ∀ q ∈ closure half, J (f q) ∈ closure half ∧ h (J (f q)) = f q := fun q hq => N14_1.inverseOn_spec (hin q hq)
  have hFc : ContinuousOn (J ∘ f) (closure half) := (N14_1.continuousOn_inverseOn hK hh.1.1.2 hh.2).comp hf.1.1.2 hin
  have hFh : ∀ q ∈ half, J (f q) ∈ half := fun q hq => by
    have h1 : f q ∈ W := hUW (hf.1.1.1.2.2.1.mapsTo hq)
    rw [hhs.2.2] at h1
    obtain ⟨p, hp', e⟩ := h1
    have h2 := hF q (subset_closure hq)
    rwa [hh.2 h2.1 (subset_closure hp') (h2.2.trans e.symm)]
  have hne : ∀ z : ℂ, 0 ≤ z.im → J (f (pt z)) ≠ pole := fun z hz e => by
    have h2 := (hF _ (N4_5.pt_mem_closure_half hz)).2
    rw [e, hh.1.2.2] at h2
    exact hfin z hz h2.symm
  set F : ℂ → ℂ := localCoord (J ∘ f) with hFdef
  have hFpt : ∀ z : ℂ, 0 ≤ z.im → pt (F z) = J (f (pt z)) := fun z hz => pt_value (hne z hz)
  have hU : pole ∉ U := fun h => hp (hUW h)
  have hcf := N17_2Chart.conformal hU hf
  have hch := N17_2Chart.conformal hp hh
  have hci := InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hch
  have hFm : MapsTo F H H := fun z hz => by
    have h1 := hFh _ (N17_2Chart.mem_half.2 hz)
    rw [← hFpt z (le_of_lt hz)] at h1
    exact N17_2Chart.mem_half.1 h1
  have hfpt : ∀ z ∈ H, pt (localCoord f z) = f (pt z) := fun z hz =>
    pt_value (finite_of hU (hf.1.1.1.2.2.1.mapsTo (N17_2Chart.mem_half.2 hz)))
  have hFd : DifferentiableOn ℂ F H := by
    refine (hci.1.comp hcf.1 fun z hz => ?_).congr fun z hz => ?_
    · show pt (localCoord f z) ∈ W
      rw [hfpt z hz]
      exact hUW (hf.1.1.1.2.2.1.mapsTo (N17_2Chart.mem_half.2 hz))
    · have h1 : localCoord h (F z) = localCoord f z := by
        show value (h (pt (F z))) = value (f (pt z))
        rw [hFpt z (le_of_lt hz), (hF _ (N4_5.pt_mem_closure_half (le_of_lt hz))).2]
      show F z = Function.invFunOn (localCoord h) QuantumZipper.H (localCoord f z)
      rw [← h1]
      exact (hch.2.injOn.leftInvOn_invFunOn (hFm hz)).symm
  have hFi : InjOn F H := fun z hz w hw e => by
    have h1 : J (f (pt z)) = J (f (pt w)) := by rw [← hFpt z (le_of_lt hz), ← hFpt w (le_of_lt hw), e]
    have cz := N4_5.pt_mem_closure_half (le_of_lt hz)
    have cw := N4_5.pt_mem_closure_half (le_of_lt hw)
    have h2 : f (pt z) = f (pt w) := by rw [← (hF _ cz).2, h1, (hF _ cw).2]
    exact OnePoint.coe_injective (hf.2 cz cw h2)
  have hFcl : ContinuousOn F {z : ℂ | 0 ≤ z.im} := fun z hz => by
    have h1 : ContinuousWithinAt (fun w => J (f (pt w))) {z : ℂ | 0 ≤ z.im} z :=
      (hFc _ (N4_5.pt_mem_closure_half hz)).comp (f := pt) OnePoint.continuous_coe.continuousAt.continuousWithinAt
        fun w hw => N4_5.pt_mem_closure_half hw
    exact ContinuousAt.comp_continuousWithinAt (f := fun w => J (f (pt w))) (N8_2Fin.continuousAt_value_WS (hne z hz)) h1
  obtain ⟨θ, hθ, hθ'⟩ := bank_order ha hf hfa
  obtain ⟨φ, hφ, hφ'⟩ := bank_order hb hh hhb
  have key : ∀ u : ℝ, 0 < u → ∃ v, 0 < v ∧ F ((s.sign * u : ℝ) : ℂ) = ((s'.sign * v : ℝ) : ℂ) ∧
      a.run (θ u) = b.run (φ v) := fun u hu => by
    have h1 : f (realPt (s.sign * u)) ∈ bank h s' := by
      rw [hhb]; exact hab (hfa ▸ ⟨_, ⟨_, sign_ray hu, rfl⟩, rfl⟩)
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := h1
    obtain ⟨v, hv, rfl⟩ := ray_sign ht
    refine ⟨v, hv, ?_, by rw [(hθ' u hu).2, (hφ' v hv).2, e]⟩
    have h2 := hF _ (real_cl (s.sign * u))
    have h3 : J (f (realPt (s.sign * u))) = realPt (s'.sign * v) := hh.2 h2.1 (real_cl _) (h2.2.trans e.symm)
    exact OnePoint.coe_injective ((hFpt _ (by simp)).trans h3)
  obtain ⟨v₁, hv₁, e₁, r₁⟩ := key 1 one_pos
  obtain ⟨v₂, hv₂, e₂, r₂⟩ := key 2 two_pos
  have hlt : φ v₁ ≤ φ v₂ := by
    have h1 := ho _ (hθ' 1 one_pos).1 _ (hθ' 2 two_pos).1 (hθ (mem_Ioi.2 one_pos) (mem_Ioi.2 two_pos) one_lt_two)
    rw [r₁, r₂] at h1
    exact (prec_iff hb (Ioo_subset_Icc_self (hφ' _ hv₁).1) (Ioo_subset_Icc_self (hφ' _ hv₂).1)).1 h1
  have hle : v₁ ≤ v₂ := (hφ.le_iff_le hv₁ hv₂).1 hlt
  have hmono : ∀ l r : ℝ, (∀ t ∈ Ioo l r, 0 < s.sign * t) → StrictMonoOn (fun t : ℝ => (F (t : ℂ)).re) (Ioo l r) := fun l r hlr =>
    N6_4Fin.strictMono_of hFd hFi hFm hFcl fun t ht => by
      obtain ⟨u, hu, rfl⟩ := ray_sign (s := s) (hlr t ht)
      obtain ⟨v, -, e, -⟩ := key u hu
      rw [e]; exact Complex.ofReal_im _
  cases s <;> cases s' <;> first | rfl | exfalso
  · have h1 := hmono (-3) 0 (fun t ht => by simp only [Side.sign]; linarith [ht.2])
      (show (-1 * 2 : ℝ) ∈ Ioo (-3 : ℝ) 0 by norm_num) (show (-1 * 1 : ℝ) ∈ Ioo (-3 : ℝ) 0 by norm_num) (by norm_num)
    simp only [Side.sign] at e₁ e₂ h1
    rw [e₁, e₂, Complex.ofReal_re, Complex.ofReal_re] at h1
    linarith
  · have h1 := hmono 0 3 (fun t ht => by simp only [Side.sign]; linarith [ht.1])
      (show (1 * 1 : ℝ) ∈ Ioo (0 : ℝ) 3 by norm_num) (show (1 * 2 : ℝ) ∈ Ioo (0 : ℝ) 3 by norm_num) (by norm_num)
    simp only [Side.sign] at e₁ e₂ h1
    rw [e₁, e₂, Complex.ofReal_re, Complex.ofReal_re] at h1
    linarith

/-- **The side of an arc on two nested regions.** -/
theorem same_side (ha : a.Simple) (hb : b.Simple) (hf : StripChart f U a.start a.finish) (hfa : bank f s = a.openTrace)
    (hh : StripChart h W b.start b.finish) (hhb : bank h s' = b.openTrace) (hUW : U ⊆ W) (hp : pole ∉ W)
    (hab : a.openTrace ⊆ b.openTrace) (hs : a.start ≠ b.finish)
    (ho : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, u < v → b.precedes (a.run u) (a.run v)) : s = s' := by
  by_cases hq : ∀ z : ℂ, 0 ≤ z.im → f (pt z) ≠ b.finish
  · exact same_side_core ha hb hf hfa hh hhb hUW hp hab hq ho
  push Not at hq
  obtain ⟨z, hz, he⟩ := hq
  have hzc := N4_5.pt_mem_closure_half hz
  obtain ⟨g, V, hg, hV, hgb, hgK, -⟩ := exists_wedge s (K := {pt z}) isClosed_singleton (singleton_subset_iff.2 hzc)
    (fun h => hs (by rw [← hf.1.2.1, ← he, ← mem_singleton_iff.1 h])) (fun h => OnePoint.coe_ne_infty z (mem_singleton_iff.1 h).symm)
    (disjoint_left.2 fun x hx hx' => by
      rw [mem_singleton_iff.1 hx] at hx'
      have h1 : f (pt z) ∈ b.openTrace := hab (hfa ▸ mem_image_of_mem f hx')
      rw [he] at h1
      obtain ⟨t, ht, e⟩ := h1
      exact ht.2.ne (hb (Ioo_subset_Icc_self ht) mem1 e))
  have hU : pole ∉ U := fun h => hp (hUW h)
  have hc := N17_2Comp.stripChart_comp hU hf hg hV
  rw [hf.1.2.1, hf.1.2.2] at hc
  refine same_side_core ha hb hc ?_ hh hhb ?_ hp hab (fun w hw e => ?_) ho
  · unfold bank at hgb ⊢
    rw [image_comp, hgb]; exact hfa
  · rintro _ ⟨x, hx, rfl⟩; exact hUW (hf.1.1.1.2.2.1.mapsTo (hV hx))
  · have h1 : g (pt w) = pt z := hf.2 (N17_2Comp.chart_mapsTo hg hV (N4_5.pt_mem_closure_half hw)) hzc (e.trans he.symm)
    exact disjoint_left.1 hgK (mem_singleton _) ⟨pt w, N4_5.pt_mem_closure_half hw, h1⟩

end IGBlueprint.Lib.N47_2Fin
