import IGBlueprint.Lib.N11_4SrgCom
import IGBlueprint.Lib.N11_4RrdOrd
import IGBlueprint.Lib.N27_3_Match
import IGBlueprint.Lib.N68_2FinDsc
import IGBlueprint.Lib.N77_3FinFac

/-! # Node 11.4, the order for the gate `0`: the crossing on the line of the chart

`chase`: points of the closed half plane which a chart joins in every neighbourhood of a closed set `C` lie in one connected set with picture in `C`.
`cross_order`: a simple arc `c` which ends at the image of `0` and begins on the rest `K` of the boundary is run backwards on each ray of the line where the
chart has its values in `K ∪ c`: first the whole arc in order, and after its first point no point of the arc off `K` is seen again. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sre
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N7_3Fin (realPt_mem)
open IGBlueprint.Lib.N11_4Sqn (real_cont)

local notation "I" => unitInterval

/-- **Joined in every neighbourhood.** -/
theorem chase {f : SphereMap} {R : Region} (hf : Extended f half R) (hR : R ⊆ half) {C : Set Sph} (hC : IsClosed C) {a : Sph} (ha : a ∈ closure half)
    (hfa : f a ∈ C) {B : Set Sph} (hB : B ⊆ closure half) (hfB : ∀ b ∈ B, f b ∈ C)
    (h : ∀ b ∈ B, ∀ O, IsOpen O → C ⊆ O → ∀ U ∈ 𝓝 a, ∀ W ∈ 𝓝 b, ∃ u ∈ U ∩ half, ∃ w ∈ W ∩ half, ∃ S ⊆ O ∩ R, IsPreconnected S ∧ f u ∈ S ∧ f w ∈ S) :
    ∃ D, IsPreconnected D ∧ D ⊆ closure half ∧ f '' D ⊆ C ∧ a ∈ D ∧ B ⊆ D := by
  set K : Set Sph := closure half ∩ f ⁻¹' C with hKd
  have hK : IsClosed K := hf.2.preimage_isClosed_of_isClosed isClosed_closure hC
  have aK : a ∈ K := ⟨ha, hfa⟩
  have sK : connectedComponentIn K a ⊆ K := connectedComponentIn_subset _ _
  refine ⟨connectedComponentIn K a, isPreconnected_connectedComponentIn, fun p hp => (sK hp).1, ?_, mem_connectedComponentIn aK, fun b hb => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact (sK hp).2
  by_contra hn
  have bK : b ∈ K := ⟨hB hb, hfB b hb⟩
  obtain ⟨K₁, h1, h2, h3, h4, h5⟩ := N11_4Sqn.split hK (isClosed_singleton (x := b)) aK (disjoint_singleton_right.2 hn)
  obtain ⟨U₁, U₂, o1, o2, s1, s2, d⟩ := normal_separation h1 h2 disjoint_sdiff_right
  set O : Set Sph := (f '' (closure half \ (U₁ ∪ U₂)))ᶜ with hO
  have oO : IsOpen O :=
    ((isClosed_closure.isCompact.diff (o1.union o2)).image_of_continuousOn (hf.2.mono sdiff_subset)).isClosed.isOpen_compl
  have CO : C ⊆ O := by
    rintro _ hp ⟨p, hp', rfl⟩
    refine hp'.2 ?_
    by_cases k : p ∈ K₁
    · exact Or.inl (s1 k)
    · exact Or.inr (s2 ⟨⟨hp'.1, hp⟩, k⟩)
  have a1 : a ∈ U₁ := s1 (h3 (mem_connectedComponentIn aK))
  have b2 : b ∈ U₂ := s2 ⟨bK, fun k => disjoint_left.1 h5 k rfl⟩
  obtain ⟨u, hu, w, hw, S, hS, cS, fu, fw⟩ := h b hb O oO CO U₁ (o1.mem_nhds a1) U₂ (o2.mem_nhds b2)
  have cT := N11_4Tfr.ret_conn hf hR cS fun p hp => (hS hp).2
  have sT : half ∩ f ⁻¹' S ⊆ U₁ ∪ U₂ := fun p hp => by
    by_contra k
    exact (hS hp.2).1 ⟨p, ⟨subset_closure hp.1, k⟩, rfl⟩
  obtain ⟨p, -, p1, p2⟩ := cT U₁ U₂ o1 o2 sT ⟨u, ⟨hu.2, fu⟩, hu.1⟩ ⟨w, ⟨hw.2, fw⟩, hw.1⟩
  exact disjoint_left.1 d p1 p2

theorem ray_lim (t : Side) : Tendsto (fun n : ℕ => realPt (t.sign * n)) atTop (𝓝 pole) := by
  have h1 : Tendsto (fun n : ℕ => ((t.sign * n : ℝ) : ℂ)) atTop (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have h3 : (fun n : ℕ => ‖((t.sign * n : ℝ) : ℂ)‖) = fun n : ℕ => (n : ℝ) := by
      funext n
      have a : |t.sign| = 1 := by cases t <;> norm_num [Side.sign, Side.select]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, a, one_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    rw [h3]
    exact tendsto_natCast_atTop_atTop
  exact OnePoint.tendsto_coe_infty.comp h1

theorem ray_cont (t : Side) : Continuous fun y : ℝ => realPt (t.sign * y) := real_cont.comp (continuous_const.mul continuous_id)

/-- The arc seen at `x` is seen before `x` from there on. -/
theorem back {f : SphereMap} {R : Region} (hf : Extended f half R) (hR : R ⊆ half) {c : Curve} (hc : c.Simple) {K : Set Sph} (hKc : IsPreconnected K)
    (hKR : Disjoint K R) (h0 : f (pt 0) = c.finish) (once : ∀ q ∈ closure half, f q = c.finish → q = pt 0) (h1 : c.start ∈ K) (h2 : ∀ s ∈ Ioc (0 : ℝ) 1, c.run s ∉ K) (hcR : Disjoint c.trace R) (hp : pole ∉ c.trace)
    (hg : f pole ∈ K) {t : Side} (hb : ∀ y : ℝ, 0 ≤ y → f (realPt (t.sign * y)) ∈ K ∪ c.trace) {x y s : ℝ} (hy : 0 ≤ y) (hyx : y < x) (hs : s ∈ Ioc (0 : ℝ) 1)
    (hx : f (realPt (t.sign * x)) = c.run s) : f (realPt (t.sign * y)) ∈ c.run '' Icc s 1 := by
  have e0 : realPt 0 = pt 0 := N7_3Fin.realPt_zero
  rcases hy.eq_or_lt with rfl | hy
  · rw [mul_zero, e0, h0]; exact ⟨1, ⟨hs.2, le_rfl⟩, rfl⟩
  by_contra hn
  rcases hs.2.eq_or_lt with rfl | hs1
  · have := once _ (realPt_mem _) hx
    rw [← e0] at this
    rcases mul_eq_zero.1 (Complex.ofReal_injective (OnePoint.coe_injective this)) with k | k
    · exact N7_3Fin.sign_ne t k
    · linarith
  have cr := N11_3Fin.run_cont c
  let m : ℝ → ℝ := fun u => 1 - (1 - s) * u
  have hm : ∀ u ∈ Icc (0 : ℝ) 1, m u ∈ Icc s 1 := fun u hu => ⟨by show s ≤ 1 - (1 - s) * u; nlinarith [hu.2], by show 1 - (1 - s) * u ≤ 1; nlinarith [hu.1]⟩
  have hsI : Icc s 1 ⊆ I := Icc_subset_Icc hs.1.le le_rfl
  have hv : ∀ u ∈ Icc (0 : ℝ) 1, pt (value (c.run (m u))) = c.run (m u) := fun u hu =>
    N17_2Chart.pt_value fun e => hp (e ▸ ⟨_, hsI (hm u hu), rfl⟩)
  have cm : ContinuousOn (fun u => c.run (m u)) (Icc 0 1) := cr.comp (by fun_prop) fun u hu => hsI (hm u hu)
  refine IGBlueprint.R11w.Rrd.crosscut' hf (fun k => N17_2Comp.pole_not_mem_half (hR k)) (a := 0) (b := t.sign * y) (c := t.sign * x) (τ := fun u => value (c.run (m u))) ?_
    (N11_4Sqq.value_cont.comp cm fun u hu e => hp (e ▸ ⟨_, hsI (hm u hu), rfl⟩)) ?_ ?_ ?_ ?_ (N := K ∪ c.run '' Ico 0 s) ?_ ?_ ?_ ?_ (Or.inl hg)
  · cases t <;> simp only [Side.sign] <;> [right; left] <;> constructor <;> linarith
  · intro u hu v hv' e
    have := hc (hsI (hm u hu)) (hsI (hm v hv')) (by rw [← hv u hu, ← hv v hv']; exact congrArg pt e)
    have h3 : (1 - s) * u = (1 - s) * v := by simpa [m] using this
    exact mul_left_cancel₀ (by linarith) h3
  · rw [e0, h0, hv 0 ⟨le_rfl, zero_le_one⟩]; simp [m]; rfl
  · rw [hx, hv 1 ⟨zero_le_one, le_rfl⟩]; simp [m]
  · intro u hu
    rw [hv u hu]; exact disjoint_left.1 hcR ⟨_, hsI (hm u hu), rfl⟩
  · exact hKc.union (c.run 0) h1 ⟨0, ⟨le_rfl, hs.1⟩, rfl⟩ (isPreconnected_Ico.image _ (cr.mono fun u hu => ⟨hu.1, hu.2.le.trans hs.2⟩))
  · refine hKR.union_left (disjoint_left.2 ?_)
    rintro _ ⟨u, hu, rfl⟩
    exact disjoint_left.1 hcR ⟨u, ⟨hu.1, hu.2.le.trans hs.2⟩, rfl⟩
  · intro u hu
    rw [hv u hu]
    rintro (k | ⟨v, hv', e⟩)
    · exact h2 _ ⟨hs.1.trans_le (hm u hu).1, (hm u hu).2⟩ k
    · have := hc ⟨hv'.1, hv'.2.le.trans hs.2⟩ (hsI (hm u hu)) e
      linarith [hv'.2, (hm u hu).1]
  · rcases hb y hy.le with k | ⟨v, hv', e⟩
    · exact Or.inl k
    · refine Or.inr ⟨v, ⟨hv'.1, not_le.1 fun k => hn ⟨v, ⟨k, hv'.2⟩, e⟩⟩, e⟩

/-- **The arc is run backwards on the ray**, and after it no point of it off `K` is seen. -/
theorem cross_order {f : SphereMap} {R : Region} (hf : Extended f half R) (hR : R ⊆ half) {c : Curve} (hc : c.Simple) {K : Set Sph} (hK : IsClosed K)
    (hKc : IsPreconnected K) (hKR : Disjoint K R) (h0 : f (pt 0) = c.finish) (once : ∀ q ∈ closure half, f q = c.finish → q = pt 0) (h1 : c.start ∈ K)
    (h2 : ∀ s ∈ Ioc (0 : ℝ) 1, c.run s ∉ K) (hcR : Disjoint c.trace R) (hp : pole ∉ c.trace) (hg : f pole ∈ K) (hgc : f pole ∉ c.trace) {t : Side}
    (hb : ∀ y : ℝ, 0 ≤ y → f (realPt (t.sign * y)) ∈ K ∪ c.trace) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) ∧ StrictAntiOn g (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g s) ∧ g 1 = 0 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, f (realPt (t.sign * g s)) = c.run s) ∧ (∀ y, g 0 ≤ y → f (realPt (t.sign * y)) ∈ K) ∧
      ∀ y, 0 ≤ y → f (realPt (t.sign * y)) ∈ K → g 0 ≤ y := by
  have e0 : realPt 0 = pt 0 := N7_3Fin.realPt_zero
  have cr := N11_3Fin.run_cont c
  have cc : IsClosed c.trace := (N4_1.isCompact_trace c).isClosed
  have cG : Continuous fun y : ℝ => f (realPt (t.sign * y)) :=
    continuousOn_univ.1 (hf.2.comp (ray_cont t).continuousOn fun y _ => realPt_mem _)
  set G : ℝ → Sph := fun y => f (realPt (t.sign * y)) with hG
  have bk := fun {x y s : ℝ} => back (x := x) (y := y) (s := s) hf hR hc hKc hKR h0 once h1 h2 hcR hp hg hb
  set A : Set ℝ := {y | 0 ≤ y ∧ G y ∈ K} with hA
  have cA : IsClosed A := isClosed_Ici.inter (hK.preimage cG)
  have nA : A.Nonempty := by
    by_contra hn
    have h3 : ∀ y, 0 ≤ y → G y ∈ c.trace := fun y hy => (hb y hy).resolve_left fun k => hn ⟨y, hy, k⟩
    have h4 : Tendsto (fun n : ℕ => G n) atTop (𝓝 (f pole)) :=
      ((hf.2 pole N17_2Chart.pole_mem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ray_lim t, Eventually.of_forall fun n => realPt_mem _⟩))
    exact hgc (cc.mem_of_tendsto h4 (Eventually.of_forall fun n => h3 n (Nat.cast_nonneg n)))
  have bA : BddBelow A := ⟨0, fun y hy => hy.1⟩
  set x₁ := sInf A with hx
  have x1A : x₁ ∈ A := cA.csInf_mem nA bA
  have low : ∀ y ∈ A, x₁ ≤ y := fun y hy => csInf_le bA hy
  have G0 : G 0 = c.run 1 := by show f (realPt (t.sign * 0)) = _; rw [mul_zero, e0, h0]; rfl
  have x1p : 0 < x₁ := x1A.1.lt_of_ne fun e => h2 1 ⟨one_pos, le_rfl⟩ (by rw [← G0, e]; exact x1A.2)
  have onc : ∀ y ∈ Ico 0 x₁, G y ∈ c.trace := fun y hy => (hb y hy.1).resolve_left fun k => absurd (low y ⟨hy.1, k⟩) (not_le.2 hy.2)
  have on1 : G x₁ ∈ c.trace := cc.closure_subset_iff.2 (image_subset_iff.2 onc)
    (map_mem_closure cG (by rw [closure_Ico x1p.ne]; exact ⟨x1p.le, le_rfl⟩) fun y hy => mem_image_of_mem G hy)
  have ont : ∀ y ∈ Icc 0 x₁, G y ∈ c.trace := fun y hy => by
    rcases hy.2.eq_or_lt with rfl | k
    exacts [on1, onc y ⟨hy.1, k⟩]
  set σ : ℝ → ℝ := fun y => Function.invFunOn c.run I (G y) with hσ
  have σI : ∀ y ∈ Icc 0 x₁, σ y ∈ I := fun y hy => Function.invFunOn_mem (ont y hy)
  have σe : ∀ y ∈ Icc 0 x₁, c.run (σ y) = G y := fun y hy => Function.invFunOn_eq (ont y hy)
  have cσ : ContinuousOn σ (Icc 0 x₁) := (N27_3.continuousOn_invRun hc).comp cG.continuousOn fun y hy => ont y hy
  have m0 : (0 : ℝ) ∈ Icc 0 x₁ := ⟨le_rfl, x1p.le⟩
  have m1 : x₁ ∈ Icc 0 x₁ := ⟨x1p.le, le_rfl⟩
  have σ0 : σ 0 = 1 := hc (σI 0 m0) ⟨zero_le_one, le_rfl⟩ ((σe 0 m0).trans G0)
  have σ1 : σ x₁ = 0 := by
    by_contra k
    exact h2 (σ x₁) ⟨(σI _ m1).1.lt_of_ne (Ne.symm k), (σI _ m1).2⟩ (by rw [σe _ m1]; exact x1A.2)
  have anti : AntitoneOn σ (Icc 0 x₁) := fun y hy x hx' hyx => by
    rcases hyx.eq_or_lt with rfl | hyx
    · exact le_rfl
    rcases (σI x hx').1.eq_or_lt with k | k
    · rw [← k]; exact (σI y hy).1
    obtain ⟨v, hv, e⟩ := bk hy.1 hyx ⟨k, (σI x hx').2⟩ (σe x hx').symm
    have := hc ⟨k.le.trans hv.1, hv.2⟩ (σI y hy) (e.trans (σe y hy).symm)
    rw [← this]; exact hv.1
  have sq : ∀ a : ℝ, t.sign * (t.sign * a) = a := fun a => by rw [← mul_assoc, N11_4Srg.sign_sq t, one_mul]
  have inj : InjOn σ (Icc 0 x₁) := by
    have key : ∀ y ∈ Icc 0 x₁, ∀ x ∈ Icc 0 x₁, y < x → σ y ≠ σ x := fun y hy x hx' hyx e => by
      have k : ∀ v ∈ Icc y x, G v = G y := fun v hv => by
        have hv' : v ∈ Icc 0 x₁ := ⟨hy.1.trans hv.1, hv.2.trans hx'.2⟩
        rw [← σe v hv', ← σe y hy, le_antisymm (anti hy hv' hv.1) (e ▸ anti hv' hx' hv.2)]
      obtain ⟨a, b, hab, hs⟩ : ∃ a b : ℝ, a < b ∧ ∀ v ∈ Ioo a b, t.sign * v ∈ Icc y x := by
        cases t
        · exact ⟨-x, -y, by linarith, fun v hv => ⟨by simp only [Side.sign]; linarith [hv.2], by simp only [Side.sign]; linarith [hv.1]⟩⟩
        · exact ⟨y, x, hyx, fun v hv => ⟨by simp only [Side.sign]; linarith [hv.1], by simp only [Side.sign]; linarith [hv.2]⟩⟩
      refine N77_3Fin.Sup.ext_const hf hab (G y) fun v hv => ?_
      have := k _ (hs v hv)
      rw [← this]; show f _ = f (realPt (t.sign * (t.sign * v))); rw [sq]
    intro y hy x hx' e
    rcases lt_trichotomy y x with k | k | k
    exacts [absurd e (key y hy x hx' k), k, absurd e.symm (key x hx' y hy k)]
  have im : σ '' Icc 0 x₁ = Icc 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 σI) ?_
    have := intermediate_value_Icc' x1p.le cσ
    rwa [σ0, σ1] at this
  set g : ℝ → ℝ := Function.invFunOn σ (Icc 0 x₁) with hg'
  have gm : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Icc 0 x₁ := fun s hs => Function.invFunOn_mem (im.symm ▸ hs : s ∈ σ '' Icc 0 x₁)
  have ge : ∀ s ∈ Icc (0 : ℝ) 1, σ (g s) = s := fun s hs => Function.invFunOn_eq (im.symm ▸ hs : s ∈ σ '' Icc 0 x₁)
  have cg : ContinuousOn g (Icc 0 1) := by
    have cs : ContinuousOn (fun y => ((σ y : ℝ) : ℂ)) (Icc 0 x₁) := Complex.continuous_ofReal.comp_continuousOn cσ
    have ij : InjOn (fun y => ((σ y : ℝ) : ℂ)) (Icc 0 x₁) := fun a ha b hb e => inj ha hb (Complex.ofReal_injective e)
    have h3 := N68_2Fin.inv_cont isCompact_Icc cs ij
    have h4 : ContinuousOn (fun s : ℝ => Function.invFunOn (fun y => ((σ y : ℝ) : ℂ)) (Icc 0 x₁) (s : ℂ)) (Icc 0 1) :=
      h3.comp Complex.continuous_ofReal.continuousOn fun s hs => ⟨g s, gm s hs, by show ((σ (g s) : ℝ) : ℂ) = _; rw [ge s hs]⟩
    refine h4.congr fun s hs => ?_
    have h5 : (s : ℂ) ∈ (fun y => ((σ y : ℝ) : ℂ)) '' Icc 0 x₁ := ⟨g s, gm s hs, by show ((σ (g s) : ℝ) : ℂ) = _; rw [ge s hs]⟩
    refine inj (gm s hs) (Function.invFunOn_mem h5) ?_
    have h6 : ((σ (Function.invFunOn (fun y => ((σ y : ℝ) : ℂ)) (Icc 0 x₁) (s : ℂ)) : ℝ) : ℂ) = s := Function.invFunOn_eq h5
    rw [ge s hs]; exact (Complex.ofReal_injective h6).symm
  have g1 : g 1 = 0 := inj (gm 1 ⟨zero_le_one, le_rfl⟩) m0 (by rw [ge 1 ⟨zero_le_one, le_rfl⟩, σ0])
  have g0 : g 0 = x₁ := inj (gm 0 ⟨le_rfl, zero_le_one⟩) m1 (by rw [ge 0 ⟨le_rfl, zero_le_one⟩, σ1])
  refine ⟨g, cg, fun a ha b hb' hab => ?_, fun s hs => (gm s hs).1, g1, fun s hs => ?_, fun y hy => ?_, fun y hy hy' => g0 ▸ low y ⟨hy, hy'⟩⟩
  · by_contra k
    have := anti (gm a ha) (gm b hb') (not_lt.1 k)
    rw [ge a ha, ge b hb'] at this
    linarith
  · show G (g s) = _; rw [← σe _ (gm s hs), ge s hs]
  · rw [g0] at hy
    rcases hy.eq_or_lt with rfl | hy
    · exact x1A.2
    by_contra k
    obtain ⟨s, hs, e⟩ := (hb y (x1p.le.trans hy.le)).resolve_left k
    have s0 : 0 < s := hs.1.lt_of_ne fun e' => k (by rw [← e, ← e']; exact h1)
    obtain ⟨v, hv, e'⟩ := bk x1p.le hy ⟨s0, hs.2⟩ e.symm
    exact h2 v ⟨s0.trans_le hv.1, hv.2⟩ (by rw [e']; exact x1A.2)

end IGBlueprint.Lib.N11_4Sre
