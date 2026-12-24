import IGBlueprint.Lib.N11_4TfsKep
import IGBlueprint.Lib.N11_4TfrSid
import IGBlueprint.Lib.N11_4SqhNbr

/-! # Node 11.4, the readings of the alternative chord: germs and the change of charts

`germ`: a component which comes to a boundary point off a closed set holds all points near it. `gate_nbr`: near a point of a gate of the half plane the half plane is the
gate, and the line is its rail. `chg`: the change of charts `ψ = f₁⁻¹ ∘ f₀` at all boundary points near which `f₀` runs in the second domain; `mono_at`: there it is a strictly
increasing function on the line. -/

set_option autoImplicit false
open Set Filter Topology Metric Complex

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Rch (pt_half up_mono)

theorem half_fin {p : Sph} (h : p ∈ half) : p ≠ pole := fun e => N17_2Comp.pole_not_mem_half (e ▸ h)
theorem half_open : IsOpen half := N17_2Far.isOpen_half
theorem real_cl (x : ℝ) : realPt x ∈ closure half := StrongMarkov.pt_mem_closure_half' (by simp)
theorem real_off (x : ℝ) : realPt x ∉ half := N11_4Tfr.real_off x
theorem ptc : Continuous pt := OnePoint.continuous_coe
theorem rpc : Continuous realPt := ptc.comp Complex.continuous_ofReal
theorem rp_inj {x y : ℝ} (h : realPt x = realPt y) : x = y := N11_4Sqh.rp_inj h

/-- **Germs.** -/
theorem germ {f : SphereMap} (hf : ContinuousOn f half) {A D : Set Sph} {b q : Sph} (hD : IsClosed D) (hq : q ∉ D)
    (hoff : ∀ z ∈ half, z ∉ D → f z ∈ A) (hcl : q ∈ closure (half ∩ f ⁻¹' connectedComponentIn A b)) :
    ∀ᶠ z in 𝓝[half] q, f z ∈ connectedComponentIn A b := by
  obtain ⟨W, hW, hWn, hc, hh⟩ := half_local (q := q) (s := Dᶜ) (mem_nhdsWithin_of_mem_nhds (hD.isOpen_compl.mem_nhds hq))
  obtain ⟨O, hO, hqO, hs⟩ := mem_nhdsWithin.1 hWn
  obtain ⟨r, hr, hr'⟩ := _root_.mem_closure_iff.1 hcl O hO hqO
  have h1 : r ∈ W := hs ⟨hr, hr'.1⟩
  have h2 : f '' W ⊆ connectedComponentIn A b := by
    rw [connectedComponentIn_eq hr'.2]
    refine (hc.image f (hf.mono hh)).subset_connectedComponentIn ⟨r, h1, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hoff z (hh hz) (hW hz)
  exact mem_of_superset hWn fun z hz => h2 ⟨z, hz, rfl⟩

/-- **Near a point of a gate.** -/
theorem gate_nbr {g : Gate} (gc : ContinuousOn g withRails) (gi : InjOn g withRails) (gm : MapsTo g rect half)
    (gr : ∀ z ∈ withRails \ rect, ∃ y : ℝ, g z = realPt y) {w : ℂ} (hw : w ∈ withRails) :
    g '' rect ∈ 𝓝[half] (g w) ∧ ∀ y : ℝ, g w = realPt y → ∀ᶠ r : ℝ in 𝓝 y, ∃ z ∈ withRails \ rect, g z = realPt r := by
  -- a narrower gate, whose closure is in the gate
  obtain ⟨c, c0, c1, hc⟩ : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ |w.re| < 4 * c := by
    have := hw.1
    refine ⟨(|w.re| / 4 + 1) / 2, by positivity, by linarith, by linarith⟩
  set S : ℂ → ℂ := fun z => ⟨c * z.re, z.im⟩ with hS
  have Sc : Continuous S := by
    have : S = fun z : ℂ => ((c * z.re : ℝ) : ℂ) + (z.im : ℂ) * I := by
      funext z; apply Complex.ext <;> simp [hS]
    rw [this]; fun_prop
  have Si : Function.Injective S := fun a b e => by
    have h1 : (S a).re = (S b).re := congrArg Complex.re e
    have h2 : (S a).im = (S b).im := congrArg Complex.im e
    exact Complex.ext (mul_left_cancel₀ c0.ne' h1) h2
  have abs1 : ∀ z : ℂ, |(S z).re| = c * |z.re| := fun z => by
    show |c * z.re| = _
    rw [abs_mul, abs_of_pos c0]
  have Sl : MapsTo S N11_4Scw.long withRails := fun z hz => by
    refine ⟨?_, hz.2⟩
    rw [abs1]
    have : |z.re| ≤ 4 := hz.1
    nlinarith
  have Sr : MapsTo S rect rect := fun z hz => by
    refine ⟨?_, hz.2⟩
    rw [abs1]
    have : |z.re| < 4 := hz.1
    nlinarith [abs_nonneg z.re]
  set F : ℂ → Sph := fun z => g (S z) with hF
  set p : ℂ := ⟨w.re / c, w.im⟩ with hp
  have Sp : S p = w := Complex.ext (by show c * (w.re / c) = w.re; field_simp) rfl
  have hpr : |p.re| < 4 := by
    show |w.re / c| < 4
    rw [abs_div, abs_of_pos c0, div_lt_iff₀ c0]; exact hc
  have pl : p ∈ N11_4Scw.long := ⟨hpr.le, hw.2⟩
  have fc : ContinuousOn F N11_4Scw.long := gc.comp Sc.continuousOn Sl
  have fi : InjOn F N11_4Scw.long := fun a ha b hb e => Si (gi (Sl ha) (Sl hb) e)
  have fu : MapsTo F rect half := fun z hz => gm (Sr hz)
  have hC : IsClosed {z : ℂ | |z.re| = 4} := isClosed_eq (continuous_abs.comp Complex.continuous_re) continuous_const
  have cas : ∀ q ∈ N11_4Scw.long, q ∉ {z : ℂ | |z.re| = 4} → q ∈ rect ∨ S q ∈ withRails \ rect := fun q hq hn => by
    by_cases h : q ∈ rect
    · exact Or.inl h
    · refine Or.inr ⟨Sl hq, fun k => h ⟨lt_of_le_of_ne hq.1 hn, k.2⟩⟩
  have hn : F '' rect ∈ 𝓝[half] F p := N11_4Sqh.nbr fc fi fu pl hC hpr.ne fun q hq hn => (cas q hq hn).imp id fun k => by
    obtain ⟨y, e⟩ := gr _ k
    show g (S q) ∉ half
    rw [e]; exact real_off y
  have eF : F p = g w := congrArg g Sp
  rw [eF] at hn
  refine ⟨mem_of_superset hn ?_, fun y hy => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨S z, Sr hz, rfl⟩
  -- the ends of the narrower gate are not near
  have cl : IsClosed (F '' N11_4Scw.long) := (N11_4Sqa.long_compact.image_of_continuousOn fc).isClosed
  have cl' : IsClosed (F '' (N11_4Scw.long ∩ {z : ℂ | |z.re| = 4})) :=
    ((N11_4Sqa.long_compact.inter_right hC).image_of_continuousOn (fc.mono inter_subset_left)).isClosed
  have np : g w ∉ F '' (N11_4Scw.long ∩ {z : ℂ | |z.re| = 4}) := by
    rintro ⟨q, hq, e⟩
    exact hpr.ne ((fi hq.1 pl (e.trans eF.symm)) ▸ hq.2)
  obtain ⟨O, hO, hwO, hOs⟩ := mem_nhdsWithin.1 hn
  have key : ∀ r : ℝ, realPt r ∈ O → realPt r ∈ F '' N11_4Scw.long := fun r hr => by
    refine cl.closure_subset (closure_mono (image_mono N11_4Scw.rect_sub_long) ?_)
    rw [_root_.mem_closure_iff]
    intro O' hO' hr'
    obtain ⟨q, hq, hq'⟩ := _root_.mem_closure_iff.1 (real_cl r) (O ∩ O') (hO.inter hO') ⟨hr, hr'⟩
    exact ⟨q, hq.2, hOs ⟨hq.1, hq'⟩⟩
  have e1 : ∀ᶠ r : ℝ in 𝓝 y, realPt r ∈ O ∩ (F '' (N11_4Scw.long ∩ {z : ℂ | |z.re| = 4}))ᶜ :=
    rpc.continuousAt.eventually ((hO.inter cl'.isOpen_compl).mem_nhds (hy ▸ ⟨hwO, np⟩))
  filter_upwards [e1] with r hr
  obtain ⟨q, hq, e⟩ := key r hr.1
  have hn4 : q ∉ {z : ℂ | |z.re| = 4} := fun h => hr.2 ⟨q, ⟨hq, h⟩, e⟩
  rcases cas q hq hn4 with h | h
  · exact absurd (e ▸ fu h) (real_off r)
  · exact ⟨S q, h, e⟩

/-! ### The change of charts -/

/-- The points near which `f₀` runs in `V₁`. -/
def Sg (f₀ : SphereMap) (V₁ : Region) : Set Sph := {q ∈ closure half | ∀ᶠ z in 𝓝[half] q, f₀ z ∈ V₁}

theorem sg_open {f₀ : SphereMap} {V₁ : Region} {q : Sph} (h : q ∈ Sg f₀ V₁) : ∃ O, IsOpen O ∧ q ∈ O ∧ O ∩ closure half ⊆ Sg f₀ V₁ := by
  obtain ⟨O, hO, hq, hs⟩ := mem_nhdsWithin.1 h.2
  exact ⟨O, hO, hq, fun r hr => ⟨hr.2, mem_nhdsWithin.2 ⟨O, hO, hr.1, hs⟩⟩⟩

/-- **The change of charts.** -/
theorem chg {f₀ f₁ : SphereMap} {V₀ V₁ : Region} (h₀ : Extended f₀ half V₀) (v₀ : V₀ ⊆ half) (h₁ : Extended f₁ half V₁) (v₁ : V₁ ⊆ half) :
    ∃ ψ : SphereMap, ContinuousOn ψ (Sg f₀ V₁) ∧ (∀ q ∈ Sg f₀ V₁, f₁ (ψ q) = f₀ q) ∧ MapsTo ψ (Sg f₀ V₁) (closure half) ∧
      MapsTo ψ (half ∩ f₀ ⁻¹' V₁) half ∧ half ∩ f₀ ⁻¹' V₁ ⊆ Sg f₀ V₁ ∧
      ∀ z, pt z ∈ half ∩ f₀ ⁻¹' V₁ → DifferentiableAt ℂ (localCoord ψ) z := by
  obtain ⟨ψ, c, e, m, mS, d⟩ := chart_change h₁ v₁ h₀.2 (fun z hz => h₀.1.2.2.2.2 z hz.1 (half_fin (v₀ (h₀.1.2.2.1.mapsTo hz.1))))
    (S := Sg f₀ V₁) (fun q h => h.1) fun q h => h.2
  have hs : half ∩ f₀ ⁻¹' V₁ ⊆ Sg f₀ V₁ := fun q hq => by
    have ho : IsOpen (half ∩ f₀ ⁻¹' V₁) := (h₀.2.mono subset_closure).isOpen_inter_preimage half_open h₁.1.2.1.1
    exact ⟨subset_closure hq.1, mem_of_superset (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hq)) fun z hz => hz.2⟩
  exact ⟨ψ, c.mono subset_union_left, fun q hq => e (Or.inl hq), mS, m, hs, d⟩

/-- **On the line the change of charts increases.** -/
theorem mono_at {f₀ f₁ ψ : SphereMap} {V₀ V₁ : Region} (h₀ : Extended f₀ half V₀) (h₁ : Extended f₁ half V₁)
    (c : ContinuousOn ψ (Sg f₀ V₁)) (e : ∀ q ∈ Sg f₀ V₁, f₁ (ψ q) = f₀ q) (mS : MapsTo ψ (Sg f₀ V₁) (closure half))
    (m : MapsTo ψ (half ∩ f₀ ⁻¹' V₁) half) (d : ∀ z, pt z ∈ half ∩ f₀ ⁻¹' V₁ → DifferentiableAt ℂ (localCoord ψ) z)
    {x₀ : ℝ} (hx : realPt x₀ ∈ Sg f₀ V₁) (hp : ψ (realPt x₀) ≠ pole) (hre : ∀ᶠ r : ℝ in 𝓝 x₀, f₀ (realPt r) ∉ V₁) :
    ∃ δ > 0, ∃ h : ℝ → ℝ, ContinuousOn h (Ioo (x₀ - δ) (x₀ + δ)) ∧ StrictMonoOn h (Ioo (x₀ - δ) (x₀ + δ)) ∧
      ∀ r ∈ Ioo (x₀ - δ) (x₀ + δ), realPt r ∈ Sg f₀ V₁ ∧ ψ (realPt r) = realPt (h r) := by
  obtain ⟨O, hO, hxO, hOS⟩ := sg_open hx
  have cx : ContinuousWithinAt ψ (Sg f₀ V₁) (realPt x₀) := c _ hx
  obtain ⟨O', hO', hxO', hOp⟩ := mem_nhdsWithin.1 (cx.eventually (isOpen_ne.mem_nhds hp))
  have tr : Continuous fun z : ℂ => pt ((x₀ : ℂ) + z) := ptc.comp (by fun_prop)
  have t0 : (fun z : ℂ => pt ((x₀ : ℂ) + z)) 0 = realPt x₀ := by simp [realPt]
  have ev1 : ∀ᶠ z : ℂ in 𝓝 0, pt ((x₀ : ℂ) + z) ∈ O ∩ O' := tr.continuousAt.eventually ((hO.inter hO').mem_nhds (t0 ▸ ⟨hxO, hxO'⟩))
  have ev2 : ∀ᶠ z : ℂ in 𝓝 0, f₀ (realPt (x₀ + z.re)) ∉ V₁ := by
    have : Continuous fun z : ℂ => x₀ + z.re := by fun_prop
    exact (this.tendsto' 0 x₀ (by simp)).eventually hre
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (ev1.and ev2)
  have im1 : ∀ z : ℂ, ((x₀ : ℂ) + z).im = z.im := fun z => by simp
  have clz : ∀ z : ℂ, 0 ≤ z.im → pt ((x₀ : ℂ) + z) ∈ closure half := fun z hz => StrongMarkov.pt_mem_closure_half' (by rw [im1]; exact hz)
  have hS : ∀ z ∈ ball (0 : ℂ) δ, 0 ≤ z.im → pt ((x₀ : ℂ) + z) ∈ Sg f₀ V₁ := fun z hz hi => hOS ⟨(hb z hz).1.1, clz z hi⟩
  have hfin : ∀ z ∈ ball (0 : ℂ) δ, 0 ≤ z.im → ψ (pt ((x₀ : ℂ) + z)) ≠ pole := fun z hz hi => hOp ⟨(hb z hz).1.2, hS z hz hi⟩
  have hV : ∀ z ∈ ball (0 : ℂ) δ, 0 < z.im → pt ((x₀ : ℂ) + z) ∈ half ∩ f₀ ⁻¹' V₁ := fun z hz hi => by
    have h1 : pt ((x₀ : ℂ) + z) ∈ half := pt_half.2 (by rw [im1]; exact hi)
    exact ⟨h1, mem_of_mem_nhdsWithin h1 (hS z hz hi.le).2⟩
  set F : ℂ → ℂ := fun z => value (ψ (pt ((x₀ : ℂ) + z))) with hF
  have hv : ∀ z ∈ ball (0 : ℂ) δ, 0 ≤ z.im → pt (F z) = ψ (pt ((x₀ : ℂ) + z)) := fun z hz hi => N17_2Chart.pt_value (hfin z hz hi)
  have rl : ∀ z : ℂ, z.im = 0 → pt ((x₀ : ℂ) + z) = realPt (x₀ + z.re) := fun z hz => congrArg pt (Complex.ext (by simp) (by simp [hz]))
  have hFr : ∀ z ∈ ball (0 : ℂ) δ, z.im = 0 → (F z).im = 0 := fun z hz hi => by
    refine le_antisymm (not_lt.1 fun h => ?_) (N9_3.im_nonneg_of_mem_closure_half (hv z hz hi.ge ▸ mS (hS z hz hi.ge)))
    have k : ψ (pt ((x₀ : ℂ) + z)) ∈ half := hv z hz hi.ge ▸ pt_half.2 h
    have k2 := h₁.1.2.2.1.mapsTo k
    rw [e _ (hS z hz hi.ge), rl z hi] at k2
    exact (hb z hz).2 k2
  have hFc : ContinuousOn F (ball (0 : ℂ) δ ∩ {z | 0 ≤ z.im}) := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (g := value) (N4_5.continuousAt_value (hfin z hz.1 hz.2))
      ((c.comp tr.continuousOn fun w hw => hS w hw.1 hw.2 : ContinuousOn _ (ball (0 : ℂ) δ ∩ {z | 0 ≤ z.im})) z hz)
  have hm := up_mono (f := F) (δ := δ) hFc (fun z hz => by
      have h1 := d ((x₀ : ℂ) + z) (hV z hz.1 hz.2)
      have h2 : DifferentiableAt ℂ (fun z : ℂ => localCoord ψ ((x₀ : ℂ) + z)) z := h1.comp z (differentiableAt_id.const_add _)
      exact h2.differentiableWithinAt) hFr
    fun z hz hi => pt_half.1 (hv z hz (le_of_lt hi) ▸ m (hV z hz hi))
  have bm : ∀ r ∈ Ioo (x₀ - δ) (x₀ + δ), r - x₀ ∈ Ioo (-δ) δ := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hbr : ∀ t ∈ Ioo (-δ) δ, (t : ℂ) ∈ ball (0 : ℂ) δ := fun t ht => by
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]; exact ht
  have h0 : ∀ t : ℝ, (0 : ℝ) ≤ (t : ℂ).im := fun t => (ofReal_im t).ge
  have key : ∀ r ∈ Ioo (x₀ - δ) (x₀ + δ), realPt r ∈ Sg f₀ V₁ ∧ ψ (realPt r) = realPt (F ((r - x₀ : ℝ) : ℂ)).re := fun r hr => by
    have h1 := hbr _ (bm r hr)
    have e1 : pt ((x₀ : ℂ) + ((r - x₀ : ℝ) : ℂ)) = realPt r := by rw [rl _ (ofReal_im _), ofReal_re, add_sub_cancel]
    refine ⟨e1 ▸ hS _ h1 (h0 _), ?_⟩
    rw [← e1, ← hv _ h1 (h0 _)]
    exact congrArg pt (Complex.ext rfl (by rw [ofReal_im]; exact hFr _ h1 (ofReal_im _)))
  have mon : MonotoneOn (fun r : ℝ => (F ((r - x₀ : ℝ) : ℂ)).re) (Ioo (x₀ - δ) (x₀ + δ)) := fun a ha b hb hab =>
    hm (bm a ha) (bm b hb) (by linarith)
  refine ⟨δ, hδ, fun r => (F ((r - x₀ : ℝ) : ℂ)).re, ?_, fun a ha b hb hab => ?_, key⟩
  · refine Complex.continuous_re.comp_continuousOn (hFc.comp (t := ball (0 : ℂ) δ ∩ {z | 0 ≤ z.im}) (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn fun r hr => ⟨hbr _ (bm r hr), h0 _⟩)
  · refine lt_of_le_of_ne (mon ha hb hab.le) fun h => ?_
    refine N77_3Fin.Sup.ext_const h₀ hab (f₀ (realPt a)) fun t ht => ?_
    have ht' : t ∈ Ioo (x₀ - δ) (x₀ + δ) := ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
    have h3 : (F ((t - x₀ : ℝ) : ℂ)).re = (F ((a - x₀ : ℝ) : ℂ)).re :=
      le_antisymm ((mon ht' hb ht.2.le).trans h.ge) (mon ha ht' ht.1.le)
    rw [← e _ (key t ht').1, ← e _ (key a ha).1, (key t ht').2, (key a ha).2, h3]

end IGBlueprint.Lib.N11_4Tgd
