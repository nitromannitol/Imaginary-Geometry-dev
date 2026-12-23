import IGBlueprint.Lib.N34_4PinchWinding
import IGBlueprint.Lib.N34_4PinchLens
import IGBlueprint.Lib.N28_4NoSplit

/-!
# 34.4: a line that meets a pinch at the exit of a room

`pinch_matched`: three passages in one logarithmic plane, `b`, `c` the walls of the room, `a` a line
that comes from inside the closed room to the exit point and does not turn back into the open room.
If `a` obeys the meeting rule with both walls, it leaves along the wall of its own offset class.

* the winding of `a` enters both gaps with the same integer (`pinch_winding`), so the two gap values
  differ by `-π χ`;
* the two walls cannot lie on the same side of `a` (`same_wall_side`);
* the signs then force the gap with the own wall to vanish.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5
open scoped Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N28_4

/-- A matched outgoing piece forces the same offset class. -/
lemma offsets_of_matchedOut {a c : Passage} (ha : Tame a) (hc : Tame c) {k s t : ℝ}
    (h : a.matchedOut c k s t) (hpos : a.pos s = c.pos t) :
    ∃ j : ℤ, c.offset = a.offset + j * period k := by
  obtain ⟨u, -, v, -, hsu, htv, hpiece, hag⟩ := h
  obtain ⟨-, ψ, hm, hψc, hs, hu, heq⟩ := match_of_piece ha hc hsu htv hpiece
  have h2 := hag s ⟨le_rfl, hsu.le⟩ t ⟨le_rfl, htv.le⟩ hpos
  obtain ⟨d, hd, -, -, -, hla⟩ := ha.arcs s
  obtain ⟨d', hd', -, -, -, hlc⟩ := hc.arcs t
  set l := 𝓝[Ioc s u] s with hl
  haveI : l.NeBot := by
    rw [hl]
    exact mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_Ioc hsu.ne]
      exact ⟨le_rfl, hsu.le⟩)
  have hx : Tendsto (fun x : ℝ => x) l (𝓝 s) := nhdsWithin_le_nhds
  have hψ : Tendsto ψ l (𝓝 t) := by
    have h := (hψc s ⟨le_rfl, hsu.le⟩).tendsto
    rw [hs] at h
    exact h.mono_left (nhdsWithin_mono s (fun x hx => ⟨hx.1.le, hx.2⟩))
  have hz : Tendsto (fun x => ((s, t), (x, ψ x))) l (𝓝 ((s, t), (s, t))) :=
    tendsto_const_nhds.prodMk_nhds (hx.prodMk_nhds hψ)
  have hev : ∀ᶠ x in l, x ∈ Ioc s u ∧ x < s + d ∧ ψ x < t + d' := by
    have h0 : ∀ᶠ x in l, x ∈ Ioc s u := self_mem_nhdsWithin
    exact h0.and ((hx.eventually (gt_mem_nhds (by linarith))).and
      (hψ.eventually (gt_mem_nhds (by linarith))))
  obtain ⟨x, h3, hxI, hxd, hxd'⟩ := ((hz.eventually h2).and hev).exists
  have hxI' : x ∈ Icc s u := ⟨hxI.1.le, hxI.2⟩
  have hsI : s ∈ Icc s u := ⟨le_rfl, hsu.le⟩
  have htψ : t < ψ x := hs ▸ hm hsI hxI' hxI.1
  have hψv : ψ x ≤ v := hu ▸ hm.monotoneOn hxI' ⟨hsu.le, le_rfl⟩ hxI.2
  have hax : c.pos (ψ x) = a.pos x := heq hxI'
  have e := h3 hsI ⟨le_rfl, htv.le⟩ hxI' ⟨htψ.le, hψv⟩ hxI.1 htψ hpos hax.symm
  have A := hla.2 (s, x) ⟨⟨by linarith, by linarith⟩,
    ⟨by linarith [hxI.1], hxd.le⟩, hxI.1⟩
  have C := hlc.2 (t, ψ x) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hxd'.le⟩, htψ⟩
  obtain ⟨j, hj⟩ := argOf_diff A C (by
    show a.pos x - a.pos s = c.pos (ψ x) - c.pos t
    rw [hax, hpos])
  refine ⟨j, ?_⟩
  simp only [period]
  change a.offset + chi k * a.arg s x = c.offset + chi k * c.arg t (ψ x) at e
  change a.arg s x = c.arg t (ψ x) + 2 * π * j at hj
  linear_combination -e + chi k * hj

/-- The times of a proper line along an arc which lies on it. -/
lemma times_on_line {p : ℝ → ℂ} (hp : ProperLine p) {f : ℝ → ℂ} {J : Set ℝ} (hJ : IsCompact J)
    (hf : ContinuousOn f J) (hinj : InjOn f J) (hon : ∀ t ∈ J, f t ∈ range p) :
    ∃ ψ : ℝ → ℝ, ContinuousOn ψ J ∧ InjOn ψ J ∧ ∀ t ∈ J, p (ψ t) = f t := by
  have hψ : ∀ t ∈ J, p (Function.invFun p (f t)) = f t := fun t ht => Function.invFun_eq (hon t ht)
  refine ⟨fun t => Function.invFun p (f t), ?_, ?_, hψ⟩
  · intro x hx
    have hx' := hψ x hx
    have h1 : Tendsto (fun t => p (Function.invFun p (f t))) (𝓝[J] x)
        (𝓝 (p (Function.invFun p (f x)))) := by
      rw [hx']
      exact (hf x hx).tendsto.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hψ t ht).symm)
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [h1.eventually (line_near hp _ hη)] with t ht
    have := ht _ rfl
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · intro x hx y hy h
    refine hinj hx hy ?_
    rw [← hψ x hx, ← hψ y hy]
    exact congrArg p h

/-- A connected arc on two walls, away from their common point, lies on one of them. -/
lemma one_wall {f g h : ℝ → ℂ} (hg : ProperLine g) (hh : ProperLine h) {v r : ℝ} {J : Set ℝ}
    (hJ : IsPreconnected J) (hf : ContinuousOn f J) (hq : ∀ t ∈ J, f t ≠ g v ∧ f t ≠ h r)
    (hon : ∀ t ∈ J, f t ∈ g '' Iio v ∨ f t ∈ h '' Iio r)
    (hdis : ∀ t ∈ J, f t ∈ g '' Iio v → f t ∉ h '' Iio r) :
    (∀ t ∈ J, f t ∈ g '' Iio v) ∨ (∀ t ∈ J, f t ∈ h '' Iio r) := by
  have closed : ∀ {p : ℝ → ℂ}, ProperLine p → ∀ w : ℝ, IsClosed (p '' Iic w) := by
    intro p hp w
    refine isClosed_of_closure_subset fun z hz => ?_
    obtain ⟨T2, h2⟩ := eventually_atBot.1 (hp.lo.eventually (eventually_lt_atBot (z.re - 1)))
    have hK : IsClosed (p '' Icc (min T2 w) w) := (isCompact_Icc.image hp.cont).isClosed
    have : z ∈ closure (p '' Icc (min T2 w) w) := by
      refine mem_closure_iff.2 fun o ho hzo => ?_
      have hre : IsOpen {x : ℂ | z.re - 1 < x.re} := isOpen_lt continuous_const Complex.continuous_re
      obtain ⟨x, ⟨hxo, hxr⟩, t, ht, rfl⟩ := mem_closure_iff.1 hz _ (ho.inter hre)
        ⟨hzo, show z.re - 1 < z.re by linarith⟩
      refine ⟨p t, hxo, t, ⟨?_, ht⟩, rfl⟩
      by_contra hlt
      have h3 := h2 t ((not_le.1 hlt).le.trans (min_le_left _ _))
      exact absurd h3 (not_lt.2 (le_of_lt hxr))
    obtain ⟨t, ht, e⟩ := hK.closure_subset this
    exact ⟨t, ht.2, e⟩
  have strict : ∀ {p : ℝ → ℂ} (w : ℝ) (z : ℂ), z ≠ p w → z ∈ p '' Iic w → z ∈ p '' Iio w := by
    rintro p w z hz ⟨t, ht, e⟩
    exact ⟨t, lt_of_le_of_ne ht (fun h : t = w => hz (by rw [← e, h])), e⟩
  by_contra hc
  rw [not_or] at hc
  push Not at hc
  obtain ⟨⟨x, hxJ, hxg⟩, y, hyJ, hyh⟩ := hc
  have hxh := (hon x hxJ).resolve_left hxg
  have hyg := (hon y hyJ).resolve_right hyh
  have G := (closed hg v)
  have H := (closed hh r)
  have mg : ∀ z : ℂ, z ∈ g '' Iio v → z ∈ g '' Iic v := fun z hz => image_mono Iio_subset_Iic_self hz
  have mh : ∀ z : ℂ, z ∈ h '' Iio r → z ∈ h '' Iic r := fun z hz => image_mono Iio_subset_Iic_self hz
  have key := (isPreconnected_closed_iff.1 (hJ.image f hf)) _ _ G H
    (by
      rintro z ⟨t, ht, rfl⟩
      exact (hon t ht).imp (mg _) (mh _))
    ⟨f y, mem_image_of_mem f hyJ, mg _ hyg⟩ ⟨f x, mem_image_of_mem f hxJ, mh _ hxh⟩
  obtain ⟨z, ⟨t, ht, rfl⟩, hzg, hzh⟩ := key
  exact hdis t ht (strict v _ (hq t ht).1 hzg) (strict r _ (hq t ht).2 hzh)

/-- The two walls of a room do not lie on the same side of a line that passes its exit. -/
lemma same_wall_side {a b c : Passage} (ha : Tame a) (hb : Tame b) (hc : Tame c)
    (hbp : ProperLine b.pos) (hcp : ProperLine c.pos) {u v r : ℝ}
    (hab : a.pos u = b.pos v) (hac : a.pos u = c.pos r) {f : ℂ → ℂ} {V : Set ℂ}
    (hVo : IsOpen V)
    (hinj : InjOn f {x : ℂ | 0 ≤ x.im ∧ x ≠ 0})
    (hbdry : ∀ᶠ z in 𝓝 (a.pos u), z ∈ closure V → z ≠ a.pos u →
      z ∈ V ∨ ∃ x : ℝ, x ≠ 0 ∧ f x = z)
    (hfar : ∀ R : ℝ, ∀ᶠ z in 𝓝 (a.pos u), ∀ x ∈ {x : ℂ | 0 ≤ x.im ∧ x ≠ 0}, f x = z → R < ‖x‖)
    {σ τ : ℝ → ℝ} (hσ : ∀ x : ℝ, 0 < x → f x = b.pos (σ x)) (hσl : Tendsto σ atTop (𝓝[<] v))
    (hτ : ∀ x : ℝ, x < 0 → f x = c.pos (τ x)) (hτl : Tendsto τ atBot (𝓝[<] r))
    (hbs : ∀ᶠ t in 𝓝[<] v, ∃ x : ℝ, 0 < x ∧ f x = b.pos t)
    (hcs : ∀ᶠ t in 𝓝[<] r, ∃ x : ℝ, x < 0 ∧ f x = c.pos t)
    (hin : ∃ δ > 0, ∀ t ∈ Icc (u - δ) u, a.pos t ∈ closure V)
    (hout : ∃ δ > 0, ∀ t ∈ Ioc u (u + δ), a.pos t ∉ V)
    (hsb : ¬ a.sameIn b u v) (hsc : ¬ a.sameIn c u r)
    {F : Flattening} (hF : F.straight a u) {e : Side}
    (heb : F.fromSide e b v) (hec : F.fromSide e c r) : False := by
  obtain ⟨d, hd, -, hacont, hainj, -⟩ := ha.arcs u
  obtain ⟨-, hF0, N, hN, -, hFreal⟩ := hF
  obtain ⟨δ1, hδ1, hin⟩ := hin
  obtain ⟨δ2, hδ2, hout⟩ := hout
  set q := a.pos u with hq
  have hbq : b.pos v = q := hab.symm
  have hcq : c.pos r = q := hac.symm
  have hes : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]
  -- the walls lie on one side
  have hwall : ∀ᶠ z in 𝓝 q, (∀ x : ℝ, x ≠ 0 → f x = z → e.sign * (F.F z).im ≤ 0) := by
    have side : ∀ (p : Passage) (w : ℝ), F.fromSide e p w → ∀ (σ : ℝ → ℝ) (G : Filter ℝ),
        Tendsto σ G (𝓝[<] w) → ∀ᶠ x in G, e.sign * (F.F (p.pos (σ x))).im ≤ 0 := by
      intro p w hp σ G hσ
      filter_upwards [hσ.eventually hp.1] with x hx
      simp only [Flattening.height, neg_mul] at hx
      linarith
    obtain ⟨Rb, hRb⟩ := eventually_atTop.1 (side b v heb σ atTop hσl)
    obtain ⟨Rc, hRc⟩ := eventually_atBot.1 (side c r hec τ atBot hτl)
    filter_upwards [hfar (max Rb (-Rc))] with z hz x hx0 hfx
    have h := hz (x : ℂ) ⟨by simp, by exact_mod_cast hx0⟩ hfx
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    rw [← hfx]
    rcases lt_or_gt_of_ne hx0 with hx | hx
    · rw [abs_of_neg hx] at h
      have := le_max_right Rb (-Rc)
      rw [hτ x hx]
      exact hRc x (by linarith)
    · rw [abs_of_pos hx] at h
      rw [hσ x hx]
      exact hRb x ((le_max_left _ _).trans h.le)
  -- the open half disc on the other side
  have hsymm0 : F.F.symm 0 = q := by
    rw [← hF0, F.F.symm_apply_apply]
  have hsymm : Tendsto F.F.symm (𝓝 0) (𝓝 q) := by
    rw [← hsymm0]
    exact F.F.symm.continuous.tendsto 0
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 (hsymm.eventually (hbdry.and hwall))
  set W : Set ℂ := ball 0 ε ∩ {w | 0 < e.sign * w.im} with hW
  have hWc : IsPreconnected W := by
    refine ((convex_ball (0 : ℂ) ε).inter ?_).isPreconnected
    exact convex_halfSpace_gt ((e.sign • Complex.imCLM).isLinear) 0
  have h1 : IsOpen (F.F.symm ⁻¹' V) := hVo.preimage F.F.symm.continuous
  have h2 : IsOpen (F.F.symm ⁻¹' (closure V)ᶜ) :=
    isClosed_closure.isOpen_compl.preimage F.F.symm.continuous
  have hsplit : W ⊆ F.F.symm ⁻¹' V ∨ W ⊆ F.F.symm ⁻¹' (closure V)ᶜ := by
    refine hWc.subset_or_subset h1 h2 ?_ ?_
    · exact Disjoint.preimage _ (disjoint_compl_right_iff_subset.2 subset_closure)
    · intro w hw
      by_cases hwV : F.F.symm w ∈ V
      · exact Or.inl hwV
      refine Or.inr fun hcl => ?_
      have hwd : dist w 0 < ε := hw.1
      obtain ⟨hb1, hw1⟩ := hεb hwd
      have hne : F.F.symm w ≠ q := fun h => by
        have : w = 0 := F.F.symm.injective (h.trans hsymm0.symm)
        have h3 := hw.2
        rw [this] at h3
        simp at h3
      rcases hb1 hcl hne with h | ⟨x, hx0, hfx⟩
      · exact hwV h
      have h3 := hw1 x hx0 hfx
      rw [F.F.apply_symm_apply] at h3
      exact absurd h3 (not_le.2 hw.2)
  -- push a point of the axis into the half disc
  have push : ∀ (O : Set ℂ), IsOpen O → ∀ w : ℂ, w ∈ O → w.im = 0 → ‖w‖ < ε → (W ∩ O).Nonempty := by
    intro O hO w hwO hw0 hwε
    have hc : Tendsto (fun η : ℝ => w + (e.sign * η : ℝ) * I) (𝓝[>] 0) (𝓝 w) := by
      have : Continuous fun η : ℝ => w + (e.sign * η : ℝ) * I := by fun_prop
      have h := this.tendsto 0
      simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h3 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ‖w + (e.sign * η : ℝ) * I‖ < ε :=
      hc.norm.eventually (gt_mem_nhds hwε)
    obtain ⟨η, ⟨hηO, hηε⟩, hη⟩ := (((hc.eventually (hO.mem_nhds hwO)).and h3).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    refine ⟨_, ⟨by simpa using hηε, ?_⟩, hηO⟩
    show 0 < e.sign * (w + (e.sign * η : ℝ) * I).im
    rw [Complex.add_im, hw0, zero_add, Complex.mul_I_im, Complex.ofReal_re, ← mul_assoc, hes,
      one_mul]
    exact hη
  have ha0 : Tendsto (fun t => F.F (a.pos t)) (𝓝 u) (𝓝 0) := by
    have hcu : ContinuousAt a.pos u := hacont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    rw [← hF0]
    exact (F.F.continuous.tendsto _).comp hcu
  have hanear : ∀ᶠ t in 𝓝 u, t ∈ Ioo (u - d) (u + d) ∧ t ∈ N ∧ ‖F.F (a.pos t)‖ < ε := by
    refine Filter.Eventually.and (Ioo_mem_nhds (by linarith) (by linarith)) (Filter.Eventually.and hN ?_)
    have := ha0.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds hε)
  have hane : ∀ t ∈ Icc (u - d) (u + d), t ≠ u → a.pos t ≠ q := fun t ht htu h =>
    htu (hainj ht ⟨by linarith, by linarith⟩ h)
  -- a germ of `a` on the walls lies on one wall
  have germ : ∀ (l : Filter ℝ), l ≤ 𝓝 u → l.HasBasis (fun η : ℝ => 0 < η)
        (fun η => Ioo (u - η) (u + η) ∩ (if l = 𝓝[<] u then Iio u else Ioi u)) →
      (∀ᶠ t in l, t ≠ u) → (∀ᶠ t in l, ∃ x : ℝ, x ≠ 0 ∧ f x = a.pos t) →
      ∃ η > 0, η < d ∧ ((∀ t ∈ Ioo (u - η) (u + η) ∩ (if l = 𝓝[<] u then Iio u else Ioi u),
            a.pos t ∈ b.pos '' Iio v) ∨
          (∀ t ∈ Ioo (u - η) (u + η) ∩ (if l = 𝓝[<] u then Iio u else Ioi u),
            a.pos t ∈ c.pos '' Iio r)) := by
    intro l hl hbas hne hon
    have hal : Tendsto a.pos l (𝓝 q) := (ha.cont.tendsto u).mono_left hl
    have hA : ∀ᶠ z in 𝓝 q, ∀ x : ℝ, x ≠ 0 → f x = z → z ≠ q →
        z ∈ b.pos '' Iio v ∨ z ∈ c.pos '' Iio r := by
      obtain ⟨Rb, hRb⟩ := eventually_atTop.1 (hσl.eventually (self_mem_nhdsWithin))
      obtain ⟨Rc, hRc⟩ := eventually_atBot.1 (hτl.eventually (self_mem_nhdsWithin))
      filter_upwards [hfar (max Rb (-Rc))] with z hz x hx0 hfx _
      have h := hz (x : ℂ) ⟨by simp, by exact_mod_cast hx0⟩ hfx
      rw [Complex.norm_real, Real.norm_eq_abs] at h
      rcases lt_or_gt_of_ne hx0 with hx | hx
      · rw [abs_of_neg hx] at h
        have := le_max_right Rb (-Rc)
        exact Or.inr ⟨τ x, hRc x (by linarith), by rw [← hτ x hx, hfx]⟩
      · rw [abs_of_pos hx] at h
        exact Or.inl ⟨σ x, hRb x ((le_max_left _ _).trans h.le), by rw [← hσ x hx, hfx]⟩
    have hB : ∀ᶠ z in 𝓝 q, z ∈ b.pos '' Iio v → z ∉ c.pos '' Iio r := by
      obtain ⟨lb, hlb, hbs'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hbs
      obtain ⟨lc, hlc, hcs'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hcs
      have n1 := line_near hbp v (sub_pos.2 (show lb < v from hlb))
      have n2 := line_near hcp r (sub_pos.2 (show lc < r from hlc))
      rw [hbq] at n1
      rw [hcq] at n2
      filter_upwards [n1, n2] with z h1 h2
      rintro ⟨t1, ht1, e1⟩ ⟨t2, ht2, e2⟩
      obtain ⟨x, hx, ex⟩ := hbs' (show t1 ∈ Ioo lb v from ⟨by linarith [(h1 t1 e1).1], ht1⟩)
      obtain ⟨y, hy, ey⟩ := hcs' (show t2 ∈ Ioo lc r from ⟨by linarith [(h2 t2 e2).1], ht2⟩)
      have := hinj (x₁ := (x : ℂ)) (x₂ := (y : ℂ)) ⟨by simp, by exact_mod_cast hx.ne'⟩
        ⟨by simp, by exact_mod_cast hy.ne⟩ (by rw [ex, ey, e1, e2])
      have : x = y := by exact_mod_cast this
      linarith
    have hev : ∀ᶠ t in l, a.pos t ≠ q ∧ (a.pos t ∈ b.pos '' Iio v ∨ a.pos t ∈ c.pos '' Iio r) ∧
        (a.pos t ∈ b.pos '' Iio v → a.pos t ∉ c.pos '' Iio r) := by
      have hId : ∀ᶠ t in l, t ∈ Ioo (u - d) (u + d) :=
        hl (Ioo_mem_nhds (by linarith) (by linarith))
      filter_upwards [hal.eventually hA, hal.eventually hB, hon, hne, hId] with t h1 h2 h3 h4 h5
      have h6 := hane t (Ioo_subset_Icc_self h5) h4
      obtain ⟨x, hx0, hfx⟩ := h3
      exact ⟨h6, h1 x hx0 hfx h6, h2⟩
    obtain ⟨η0, hη0, hsub⟩ := hbas.eventually_iff.1 hev
    refine ⟨min η0 (d / 2), lt_min hη0 (by linarith),
      lt_of_le_of_lt (min_le_right _ _) (by linarith), ?_⟩
    set J := Ioo (u - min η0 (d / 2)) (u + min η0 (d / 2)) ∩
      (if l = 𝓝[<] u then Iio u else Ioi u) with hJ
    have hJs : ∀ t ∈ J, a.pos t ≠ q ∧ (a.pos t ∈ b.pos '' Iio v ∨ a.pos t ∈ c.pos '' Iio r) ∧
        (a.pos t ∈ b.pos '' Iio v → a.pos t ∉ c.pos '' Iio r) := by
      intro t ht
      refine hsub ⟨Ioo_subset_Ioo ?_ ?_ ht.1, ht.2⟩
      · linarith [min_le_left η0 (d / 2)]
      · linarith [min_le_left η0 (d / 2)]
    have hJc : IsPreconnected J := by
      refine (Convex.inter (convex_Ioo _ _) ?_).isPreconnected
      split_ifs
      · exact convex_Iio u
      · exact convex_Ioi u
    exact one_wall hbp hcp hJc ha.cont.continuousOn
      (fun t ht => by rw [hbq, hcq]; exact ⟨(hJs t ht).1, (hJs t ht).1⟩)
      (fun t ht => (hJs t ht).2.1) (fun t ht => (hJs t ht).2.2)
  have basL : (𝓝[<] u).HasBasis (fun η : ℝ => 0 < η)
      (fun η => Ioo (u - η) (u + η) ∩ (if 𝓝[<] u = 𝓝[<] u then Iio u else Ioi u)) := by
    rw [if_pos rfl]
    have h := (nhds_basis_Ioo_pos u).inf_principal (Iio u)
    exact h
  have hLR : 𝓝[>] u ≠ 𝓝[<] u := by
    intro h
    have h1 : Iio u ∈ 𝓝[>] u := h ▸ self_mem_nhdsWithin
    obtain ⟨x, hx1, hx2⟩ := Filter.nonempty_of_mem (inter_mem h1 (self_mem_nhdsWithin (a := u)
      (s := Ioi u)))
    exact lt_asymm (show x < u from hx1) (show u < x from hx2)
  have basR : (𝓝[>] u).HasBasis (fun η : ℝ => 0 < η)
      (fun η => Ioo (u - η) (u + η) ∩ (if 𝓝[>] u = 𝓝[<] u then Iio u else Ioi u)) := by
    rw [if_neg hLR]
    exact (nhds_basis_Ioo_pos u).inf_principal (Ioi u)
  -- the incoming germ meets the open room
  have hIn : ∃ᶠ t in 𝓝[<] u, a.pos t ∈ V := by
    intro hno
    have hcl : ∀ᶠ t in 𝓝[<] u, a.pos t ∈ closure V ∧ t ≠ u := by
      have h0 : ∀ᶠ t in 𝓝[<] u, t ∈ Ioo (u - δ1) u := Ioo_mem_nhdsLT (by linarith)
      filter_upwards [h0] with t ht
      exact ⟨hin t ⟨ht.1.le, ht.2.le⟩, ht.2.ne⟩
    have hon : ∀ᶠ t in 𝓝[<] u, ∃ x : ℝ, x ≠ 0 ∧ f x = a.pos t := by
      have hal : Tendsto a.pos (𝓝[<] u) (𝓝 q) := (ha.cont.tendsto u).mono_left nhdsWithin_le_nhds
      have hId : ∀ᶠ t in 𝓝[<] u, t ∈ Ioo (u - d) (u + d) :=
        nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
      filter_upwards [hno, hcl, hal.eventually hbdry, hId] with t h1 h2 h3 h4
      exact (h3 h2.1 (hane t (Ioo_subset_Icc_self h4) h2.2)).resolve_left h1
    obtain ⟨η, hη, hηd, hw⟩ := germ _ nhdsWithin_le_nhds basL (hcl.mono fun t h => h.2) hon
    rw [if_pos rfl] at hw
    set s1 := u - η / 2 with hs1
    have hs1u : s1 < u := by linarith
    have finish : ∀ (p : Passage), Tame p → ProperLine p.pos → ∀ w : ℝ, p.pos w = q →
        (∀ t ∈ Ioo (u - η) (u + η) ∩ Iio u, a.pos t ∈ p.pos '' Iio w) → a.sameIn p u w := by
      intro p hp hpp w hpw hon
      have hJd : Icc s1 u ⊆ Icc (u - d) (u + d) := Icc_subset_Icc (by linarith) (by linarith)
      have hJo : ∀ t ∈ Icc s1 u, t < u → t ∈ Ioo (u - η) (u + η) ∩ Iio u := fun t ht htu =>
        ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, htu⟩
      obtain ⟨ψ, hψc, hψi, hψe⟩ := times_on_line hpp isCompact_Icc ha.cont.continuousOn
        (hainj.mono hJd) (fun t ht => by
          rcases ht.2.lt_or_eq with h | h
          · obtain ⟨x, -, ex⟩ := hon t (hJo t ht h)
            exact ⟨x, ex⟩
          · exact ⟨w, by rw [hpw, h]⟩)
      have huI : u ∈ Icc s1 u := ⟨hs1u.le, le_rfl⟩
      have hsI : s1 ∈ Icc s1 u := ⟨le_rfl, hs1u.le⟩
      have hψu : ψ u = w := hpp.inj (by rw [hψe u huI, hpw])
      have hψs : ψ s1 < w := by
        obtain ⟨x, hx, ex⟩ := hon s1 (hJo s1 hsI hs1u)
        have : ψ s1 = x := hpp.inj (by rw [hψe s1 hsI, ex])
        rw [this]
        exact hx
      have hmono : StrictMonoOn ψ (Icc s1 u) := by
        rcases hψc.strictMonoOn_of_injOn_Icc' hs1u.le hψi with h | h
        · exact h
        · have := h hsI huI hs1u
          linarith
      have hm := piece_of_match ha hp (s := s1) (t := ψ s1) (u := u) (v := w)
        ⟨hs1u, ψ, hmono, hψc, rfl, hψu, fun t ht => hψe t ht⟩
      exact ⟨s1, by rw [ha.all]; trivial, ψ s1, by rw [hp.all]; trivial, hs1u, hm.1, hm.2⟩
    rcases hw with hw | hw
    · exact hsb (finish b hb hbp v hbq hw)
    · exact hsc (finish c hc hcp r hcq hw)
  -- the outgoing germ leaves the closed room
  have hOut : ∃ᶠ t in 𝓝[>] u, a.pos t ∉ closure V := by
    intro hyes
    have hcl : ∀ᶠ t in 𝓝[>] u, a.pos t ∈ closure V ∧ t ≠ u ∧ a.pos t ∉ V := by
      have h0 : ∀ᶠ t in 𝓝[>] u, t ∈ Ioo u (u + δ2) := Ioo_mem_nhdsGT (by linarith)
      filter_upwards [hyes, h0] with t h1 ht
      exact ⟨not_not.1 h1, ht.1.ne', hout t ⟨ht.1, ht.2.le⟩⟩
    have hon : ∀ᶠ t in 𝓝[>] u, ∃ x : ℝ, x ≠ 0 ∧ f x = a.pos t := by
      have hal : Tendsto a.pos (𝓝[>] u) (𝓝 q) := (ha.cont.tendsto u).mono_left nhdsWithin_le_nhds
      have hId : ∀ᶠ t in 𝓝[>] u, t ∈ Ioo (u - d) (u + d) :=
        nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
      filter_upwards [hcl, hal.eventually hbdry, hId] with t h2 h3 h4
      exact (h3 h2.1 (hane t (Ioo_subset_Icc_self h4) h2.2.1)).resolve_left h2.2.2
    obtain ⟨η, hη, hηd, hw⟩ := germ _ nhdsWithin_le_nhds basR (hcl.mono fun t h => h.2.1) hon
    rw [if_neg hLR] at hw
    obtain ⟨ηN, hηN, hNb⟩ := Metric.mem_nhds_iff.1 hN
    set s1 := u + min (η / 2) (ηN / 2) with hs1
    have hmin : 0 < min (η / 2) (ηN / 2) := lt_min (by linarith) (by linarith)
    have hs1u : u < s1 := by linarith
    have hs1η : s1 ≤ u + η / 2 := by
      have := min_le_left (η / 2) (ηN / 2)
      linarith
    have hs1N : ∀ y ∈ Icc u s1, y ∈ N := fun y hy => hNb (by
      have := min_le_right (η / 2) (ηN / 2)
      rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    have finish : ∀ (p : Passage), ProperLine p.pos → ∀ w : ℝ, p.pos w = q → F.fromSide e p w →
        (∀ t ∈ Ioo (u - η) (u + η) ∩ Ioi u, a.pos t ∈ p.pos '' Iio w) → False := by
      intro p hpp w hpw hside hon
      have hJd : Icc u s1 ⊆ Icc (u - d) (u + d) := Icc_subset_Icc (by linarith) (by linarith)
      have hJo : ∀ t ∈ Icc u s1, u < t → t ∈ Ioo (u - η) (u + η) ∩ Ioi u := fun t ht htu =>
        ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, htu⟩
      obtain ⟨ψ, hψc, hψi, hψe⟩ := times_on_line hpp isCompact_Icc ha.cont.continuousOn
        (hainj.mono hJd) (fun t ht => by
          rcases ht.1.lt_or_eq with h | h
          · obtain ⟨x, -, ex⟩ := hon t (hJo t ht h)
            exact ⟨x, ex⟩
          · exact ⟨w, by rw [hpw, ← h]⟩)
      have huI : u ∈ Icc u s1 := ⟨le_rfl, hs1u.le⟩
      have hsI : s1 ∈ Icc u s1 := ⟨hs1u.le, le_rfl⟩
      have hψu : ψ u = w := hpp.inj (by rw [hψe u huI, hpw])
      have hψs : ψ s1 < w := by
        obtain ⟨x, hx, ex⟩ := hon s1 (hJo s1 hsI hs1u)
        have : ψ s1 = x := hpp.inj (by rw [hψe s1 hsI, ex])
        rw [this]
        exact hx
      have hflat : ∀ᶠ t in 𝓝[<] w, ¬ 0 < F.height e p t := by
        filter_upwards [Ioo_mem_nhdsLT hψs] with t ht
        obtain ⟨x, hx, ex⟩ := intermediate_value_Icc' hs1u.le hψc
          (show t ∈ Icc (ψ s1) (ψ u) from ⟨ht.1.le, hψu ▸ ht.2.le⟩)
        have hxN : (F.F (a.pos x)).im = 0 := hFreal x (hs1N x hx)
        rw [Flattening.height, ← ex, hψe x hx, hxN, mul_zero]
        exact lt_irrefl _
      exact hside.2 hflat
    rcases hw with hw | hw
    · exact finish b hbp v hbq heb hw
    · exact finish c hcp r hcq hec hw
  -- contradiction
  obtain ⟨t1, ht1V, ht1⟩ := (hIn.and_eventually (nhdsWithin_le_nhds hanear)).exists
  obtain ⟨t2, ht2V, ht2⟩ := (hOut.and_eventually (nhdsWithin_le_nhds hanear)).exists
  have n1 := push _ h1 (F.F (a.pos t1)) (by simpa using ht1V) (hFreal t1 ht1.2.1) ht1.2.2
  have n2 := push _ h2 (F.F (a.pos t2)) (by simpa using ht2V) (hFreal t2 ht2.2.1) ht2.2.2
  rcases hsplit with h | h
  · obtain ⟨w, hw, hw'⟩ := n2
    exact hw' (subset_closure (h hw))
  · obtain ⟨w, hw, hw'⟩ := n1
    exact h hw (subset_closure hw')

/-- The limit of the lifted secant angle towards the end of a wall. -/
lemma angle_limit {p : Passage} {F : Flattening} (hF : PairLift univ F.F F.L) {w t d : ℝ}
    (hd : 0 < d) (hls : liftedSecants (Icc (w - d) (w + d)) p.pos p.arg)
    (ht : t ∈ Ioo (w - d) w) (hne : p.pos t ≠ p.pos w) (hpc : ContinuousAt p.pos w)
    {σ : ℝ → ℝ} (hσ : Tendsto σ atTop (𝓝[<] w)) {A : ℝ → ℝ}
    (hA : ∀ᶠ M in atTop, A M = p.arg t (σ M)) :
    Tendsto (fun M => A M + F.L (p.pos t) (p.pos (σ M))) atTop (𝓝 (F.angle p t w)) := by
  have hσ' : Tendsto σ atTop (𝓝 w) := hσ.mono_right nhdsWithin_le_nhds
  have hmem : (t, w) ∈ secantDomain (Icc (w - d) (w + d)) :=
    ⟨⟨ht.1.le, by linarith [ht.2]⟩, ⟨by linarith, by linarith⟩, ht.2⟩
  have hev : ∀ᶠ M in atTop, (t, σ M) ∈ secantDomain (Icc (w - d) (w + d)) := by
    filter_upwards [hσ.eventually (Ioo_mem_nhdsLT ht.2)] with M hM
    exact ⟨hmem.1, ⟨by linarith [ht.1, hM.1], by linarith [hM.2]⟩, hM.1⟩
  have h1 : Tendsto (fun M => p.arg t (σ M)) atTop (𝓝 (p.arg t w)) := by
    have h := (hls.1 (t, w) hmem).tendsto
    exact h.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds hσ', hev⟩)
  have h2 : Tendsto (fun M => F.L (p.pos t) (p.pos (σ M))) atTop
      (𝓝 (F.L (p.pos t) (p.pos w))) := by
    have hopen : IsOpen {z : ℂ × ℂ | z.1 ∈ (univ : Set ℂ) ∧ z.2 ∈ (univ : Set ℂ) ∧ z.1 ≠ z.2} := by
      simp only [mem_univ, true_and]
      exact isOpen_ne_fun continuous_fst continuous_snd
    have h := hF.1.continuousAt (hopen.mem_nhds (x := (p.pos t, p.pos w))
      ⟨mem_univ _, mem_univ _, hne⟩)
    exact h.tendsto.comp (tendsto_const_nhds.prodMk_nhds (hpc.tendsto.comp hσ'))
  exact (h1.add h2).congr' (by
    filter_upwards [hA] with M hM
    rw [hM])

/-- A line from inside a room that reaches its exit, and obeys the meeting rule with both walls,
leaves along the wall of its own offset class. -/
theorem pinch_matched (k : ℝ) (hk : 8/3 < k) (hu : k < 4) (l : Lens) (a b c : Passage)
    (ha : Tame a) (hb : Tame b) (hc : Tame c) (hbl : b.line) (hcl : c.line)
    (hinc : l.incident b c) (hcal : l.calibrated b c)
    (hoff : c.offset = b.offset - π * chi k)
    (u v r : ℝ) (hab : a.pos u = b.pos v) (hac : a.pos u = c.pos r)
    (hin : ∃ δ > 0, ∀ t ∈ Icc (u - δ) u, a.pos t ∈ closure (points l.dom))
    (hexit : packed (a.pos u) = l.exit)
    (hout : ∃ δ > 0, ∀ t ∈ Ioc u (u + δ), a.pos t ∉ points l.dom)
    (R : (a.sameIn b u v → a.matchedIn b k u v ∧ a.matchedOut b k u v) ∧
      (¬ a.sameIn b u v → a.rule b k u v))
    (S : (a.sameIn c u r → a.matchedIn c k u r ∧ a.matchedOut c k u r) ∧
      (¬ a.sameIn c u r → a.rule c k u r)) :
    ((∃ j : ℤ, a.offset = b.offset + j * period k) → a.sameOut b u v) ∧
      ((∃ j : ℤ, a.offset = c.offset + j * period k) → a.sameOut c u r) := by
  have hchi : 0 < chi k := chi_pos_of_lt (by linarith) hu
  have hP : period k = 2 * π * chi k := rfl
  have hπχ : 0 < π * chi k := mul_pos Real.pi_pos hchi
  have out_of : ∀ (p : Passage) (w : ℝ), a.matchedOut p k u w → a.sameOut p u w := by
    rintro p w ⟨x, hx, y, hy, h1, h2, h3⟩
    exact ⟨x, hx, y, hy, h1, h2, h3.1⟩
  have halves : ∀ j j' : ℤ, a.offset = b.offset + j * period k →
      a.offset = c.offset + j' * period k → False := by
    intro j j' h1 h2
    have e : ((2 * (j' - j) : ℤ) : ℝ) * (π * chi k) = 1 * (π * chi k) := by
      rw [hP] at h1 h2
      push_cast
      linear_combination h1 - h2 - hoff
    have e' : (2 * (j' - j) : ℤ) = 1 := by exact_mod_cast mul_right_cancel₀ hπχ.ne' e
    omega
  have same_b : a.sameIn b u v → ∃ j : ℤ, a.offset = b.offset + j * period k := by
    intro h
    obtain ⟨j, hj⟩ := offsets_of_matchedOut ha hb (R.1 h).2 hab
    exact ⟨-j, by push_cast; linarith⟩
  have same_c : a.sameIn c u r → ∃ j : ℤ, a.offset = c.offset + j * period k := by
    intro h
    obtain ⟨j, hj⟩ := offsets_of_matchedOut ha hc (S.1 h).2 hac
    exact ⟨-j, by push_cast; linarith⟩
  by_cases sb : a.sameIn b u v
  · refine ⟨fun _ => out_of b v (R.1 sb).2, fun ⟨j', hj'⟩ => ?_⟩
    obtain ⟨j, hj⟩ := same_b sb
    exact (halves j j' hj hj').elim
  by_cases sc : a.sameIn c u r
  · refine ⟨fun ⟨j, hj⟩ => ?_, fun _ => out_of c r (S.1 sc).2⟩
    obtain ⟨j', hj'⟩ := same_c sc
    exact (halves j j' hj hj').elim
  obtain ⟨⟨eb, db, hsb⟩, hrb, -⟩ := R.2 sb
  obtain ⟨⟨ec, dc, hsc⟩, hrc, -⟩ := S.2 sc
  obtain ⟨F, hF, -⟩ := hsb.2
  obtain ⟨hsideb, m, n1, hdb, hmb, hnb⟩ := signed_transfer hsb hF
  obtain ⟨hsidec, m', n2, hdc, hmc, hnc⟩ := signed_transfer hsc hF
  have hmm : m' = m := by
    obtain ⟨w, h1, h2⟩ := (hmb.and hmc).exists
    have : (2 * π) * (m' : ℝ) = (2 * π) * (m : ℝ) := by rw [← h2, h1]
    exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' this
  subst m'
  -- the lens at its exit
  have hbp := properLine_of_line hbl
  have hcp := properLine_of_line hcl
  have hL := pinch_lens l hinc.1 b c hbp hcp v r (a.pos u) hab.symm hac.symm hexit.symm hinc.2.2
  obtain ⟨hf, hinj, hneq, hlim, hHV, hVo, hbdry, hfar, ⟨σ, hσ, hσl⟩, hbs, ⟨τ, hτ, hτl⟩, hcs⟩ := hL
  set f := l.liftMap with hfd
  set T : Set ℂ := {x | 0 ≤ x.im ∧ x ≠ 0} with hT
  set q := a.pos u with hq
  have htb := hrb eb db hsb
  have htc := hrc ec dc hsc
  -- the winding enters both gaps with the same integer
  have hturns : n1 = n2 := by
    have hFP := hF.1
    have hF0 : F.F q = 0 := hF.2.1
    obtain ⟨N, hN, hmono, hreal⟩ := hF.2.2
    obtain ⟨d, hd, -, hacont, hainj, -⟩ := ha.arcs u
    obtain ⟨δ2, hδ2, hout⟩ := hout
    obtain ⟨η, hη, hηN⟩ := Metric.mem_nhds_iff.1 hN
    set h := min (min (η / 2) (d / 2)) δ2 with hhd
    have hh : 0 < h := lt_min (lt_min (by linarith) (by linarith)) hδ2
    have hhη : h ≤ η / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hhd' : h ≤ d / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hhδ : h ≤ δ2 := min_le_right _ _
    have hIN : Icc u (u + h) ⊆ N := fun t ht => hηN (by
      rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    have hκ : 0 < (F.F (a.pos (u + h))).re := by
      have := hmono (hIN ⟨le_rfl, by linarith⟩) (hIN ⟨by linarith, le_rfl⟩) (show u < u + h by linarith)
      have h0 : F.F (a.pos u) = 0 := hF0
      change (F.F (a.pos u)).re < (F.F (a.pos (u + h))).re at this
      rwa [h0, Complex.zero_re] at this
    have haxis : ∀ w : ℂ, w.im = 0 → 0 ≤ w.re → w.re ≤ (F.F (a.pos (u + h))).re →
        ∃ t ∈ Icc u (u + h), F.F (a.pos t) = w := by
      intro w hw0 hw1 hw2
      have hc : ContinuousOn (fun t => (F.F (a.pos t)).re) (Icc u (u + h)) :=
        (Complex.continuous_re.comp (F.F.continuous.comp ha.cont)).continuousOn
      obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by linarith : u ≤ u + h) hc
        (show w.re ∈ Icc (F.F (a.pos u)).re (F.F (a.pos (u + h))).re from
          ⟨by rw [← hq, hF0]; simpa using hw1, hw2⟩)
      exact ⟨t, ht, Complex.ext e (by rw [hreal t (hIN ht), hw0])⟩
    set G : ℂ → ℂ := fun x => F.F (f x) with hG
    have hGc : ContinuousOn G T := F.F.continuous.comp_continuousOn hf
    have hG0 : ∀ x ∈ T, G x ≠ 0 := fun x hx h0 => hneq x hx (F.F.injective (h0.trans hF0.symm))
    have hGl : Tendsto G (cocompact ℂ ⊓ 𝓟 T) (𝓝 0) := by
      rw [← hF0]
      exact (F.F.continuous.tendsto q).comp hlim
    obtain ⟨R0, hR0⟩ : ∃ R0 : ℝ, ∀ x ∈ T, R0 ≤ ‖x‖ → ‖G x‖ < (F.F (a.pos (u + h))).re := by
      have h := Metric.tendsto_nhds.1 hGl _ hκ
      rw [eventually_inf_principal, ← Metric.cobounded_eq_cocompact] at h
      obtain ⟨R0, -, hR0⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h
      refine ⟨R0, fun x hx hn => ?_⟩
      have := hR0 (show x ∈ {y : ℂ | R0 ≤ ‖y‖} from hn) hx
      rwa [dist_zero_right] at this
    set Rr : ℝ := max R0 1 with hRr
    have hRpos : 0 < Rr := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hslit : ∀ x ∈ T, Rr < ‖x‖ → 0 < x.im → -G x ∈ slitPlane := by
      intro x hx hn hxi
      rw [Complex.mem_slitPlane_iff]
      by_contra hc
      rw [not_or, not_not] at hc
      have h0 : (G x).im = 0 := by simpa using hc.2
      have h1 : 0 ≤ (G x).re := by
        have := not_lt.1 hc.1
        simpa using this
      have h2 := hR0 x hx ((le_max_left _ _).trans hn.le)
      obtain ⟨t, ht, e⟩ := haxis (G x) h0 h1 ((Complex.re_le_norm _).trans h2.le)
      have e' : a.pos t = f x := F.F.injective e
      rcases ht.1.lt_or_eq with htu | htu
      · exact hout t ⟨htu, ht.2.trans (by linarith)⟩ (e' ▸ hHV x hxi)
      · exact hneq x hx (by rw [← e', ← htu])
    set Θ : ℂ → ℂ → ℝ := fun x y => l.turn x y + F.L (f x) (f y) with hΘ
    have hturn : PairLift T f l.turn := by
      have e : T = closure H \ {0} := by
        rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOf_lt_im]
        rfl
      rw [e]
      exact hinc.1.2.2.2.2
    have hΘc : ContinuousOn (fun p : ℂ × ℂ => Θ p.1 p.2) {p | p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2} := by
      refine hturn.1.add ?_
      have h1 : ContinuousOn (fun p : ℂ × ℂ => (f p.1, f p.2))
          {p | p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2} :=
        (hf.comp continuous_fst.continuousOn fun p hp => hp.1).prodMk
          (hf.comp continuous_snd.continuousOn fun p hp => hp.2.1)
      exact hFP.1.comp h1 fun p hp => ⟨mem_univ _, mem_univ _, fun h => hp.2.2 (hinj hp.1 hp.2.1 h)⟩
    have harg : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ArgOf (Θ x y) ((G y - G x) / (y - x)) := by
      intro x hx y hy hxy
      have hfxy : f x ≠ f y := fun h => hxy (hinj hx hy h)
      have A := (hturn.2 x hx y hy hxy).1
      have B := (hFP.2 (f x) (mem_univ _) (f y) (mem_univ _) hfxy).1
      have C := argOf_times A B
      have e : (f y - f x) / (y - x) * ((F.F (f y) - F.F (f x)) / (f y - f x))
          = (G y - G x) / (y - x) := by
        rw [div_mul_div_comm, mul_comm (y - x),
          mul_div_mul_left _ _ (sub_ne_zero.2 hfxy.symm)]
      rwa [e] at C
    -- one point on each wall, off the axis of the flattening
    have pick : ∀ (p : Passage), Tame p → ProperLine p.pos → ∀ (w : ℝ), p.pos w = q →
        ∀ (s : Set ℝ), (∀ᶠ t in 𝓝[<] w, ∃ x : ℝ, x ∈ s ∧ x ≠ 0 ∧ f x = p.pos t) →
        F.fromSide eb p w ∨ F.fromSide ec p w → ∀ n : ℤ,
        (∀ᶠ t in 𝓝[<] w, (F.F (p.pos t)).im ≠ 0 →
          F.angle p t w = (-F.F (p.pos t)).arg + 2 * π * n) →
        ∃ dd > 0, liftedSecants (Icc (w - dd) (w + dd)) p.pos p.arg ∧
          ∃ t ∈ Ioo (w - dd) w, ∃ x : ℝ, x ∈ s ∧ Rr < |x| ∧ f x = p.pos t ∧
            (F.F (p.pos t)).im ≠ 0 ∧ F.angle p t w = (-F.F (p.pos t)).arg + 2 * π * n := by
      intro p hp hpp w hpw s hs hside n hn
      obtain ⟨dd, hdd, -, -, -, hls⟩ := hp.arcs w
      refine ⟨dd, hdd, hls, ?_⟩
      have hfr : ∃ᶠ t in 𝓝[<] w, (F.F (p.pos t)).im ≠ 0 := by
        have key : ∀ e : Side, F.fromSide e p w → ∃ᶠ t in 𝓝[<] w, (F.F (p.pos t)).im ≠ 0 := by
          intro e he
          refine he.2.mono fun t ht h0 => ?_
          rw [Flattening.height, h0, mul_zero] at ht
          exact lt_irrefl _ ht
        exact hside.elim (key eb) (key ec)
      have hpt : Tendsto p.pos (𝓝[<] w) (𝓝 q) := by
        rw [← hpw]
        exact (hp.cont.tendsto w).mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ t in 𝓝[<] w, t ∈ Ioo (w - dd) w ∧
          (∀ x ∈ T, f x = p.pos t → Rr < ‖x‖) :=
        Filter.Eventually.and (Ioo_mem_nhdsLT (by linarith)) (hpt.eventually (hfar Rr))
      obtain ⟨t, hne, ⟨x, hxs, hx0, hfx⟩, ⟨htI, hfart⟩, hang⟩ :=
        (hfr.and_eventually (hs.and (hev.and hn))).exists
      refine ⟨t, htI, x, hxs, ?_, hfx, hne, hang hne⟩
      have := hfart x ⟨by simp, by exact_mod_cast hx0⟩ hfx
      rwa [Complex.norm_real, Real.norm_eq_abs] at this
    obtain ⟨d1, hd1, hls1, t1, ht1, x1, hx1, hx1R, hfx1, hne1, hang1⟩ :=
      pick b hb hbp v hab.symm (Ioi 0) (hbs.mono fun t ⟨x, hx, e⟩ => ⟨x, hx, hx.ne', e⟩)
        (Or.inl hsideb) n1 hnb
    obtain ⟨d2, hd2, hls2, t2, ht2, x2, hx2, hx2R, hfx2, hne2, hang2⟩ :=
      pick c hc hcp r hac.symm (Iio 0) (hcs.mono fun t ⟨x, hx, e⟩ => ⟨x, hx, hx.ne, e⟩)
        (Or.inr hsidec) n2 hnc
    have hx1p : (0 : ℝ) < x1 := hx1
    have hx2n : x2 < (0 : ℝ) := hx2
    rw [abs_of_pos hx1p] at hx1R
    rw [abs_of_neg hx2n] at hx2R
    have ex2 : (x2 : ℂ) = -((-x2 : ℝ) : ℂ) := by
      push_cast
      ring
    have hG1 : G x1 = F.F (b.pos t1) := by
      simp only [hG, hfx1]
    have hG2 : G (-((-x2 : ℝ) : ℂ)) = F.F (c.pos t2) := by
      rw [← ex2]
      simp only [hG, hfx2]
    refine pinch_winding (G := G) (Θ := Θ) (R := Rr) (ρ := x1) (ρ' := -x2) rfl hGc hG0 hGl hΘc harg
      hRpos hx1R hx2R hslit (by rw [hG1]; exact hne1) (by rw [hG2]; exact hne2) ?_ ?_
    · -- the right wall
      have hne : b.pos t1 ≠ b.pos v := fun h => ht1.2.ne (hbp.inj h)
      have hA : ∀ᶠ M : ℝ in atTop, l.turn x1 (M : ℂ) = b.arg t1 (σ M) := by
        filter_upwards [eventually_gt_atTop 0, hσl.eventually (Ioo_mem_nhdsLT ht1.2)] with M hM hM'
        have e := hcal.1 t1 (by rw [hb.all]; trivial) (σ M) (by rw [hb.all]; trivial) hM'.1 x1
          (show 0 < Side.right.sign * x1 by simpa [Side.sign] using hx1p) M
          (show 0 < Side.right.sign * M by simpa [Side.sign] using hM) hfx1 (hσ M hM)
        have e0 : (Side.right.select π 0) = 0 := by
          simp [Side.select]
        rw [e, e0, add_zero]
      have h := angle_limit (p := b) (F := F) hFP hd1 hls1 ht1 hne hb.cont.continuousAt hσl hA
      rw [hG1, ← hang1]
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with M hM
      simp only [hΘ, hfx1, hσ M hM]
    · -- the left wall
      have hne : c.pos t2 ≠ c.pos r := fun h => ht2.2.ne (hcp.inj h)
      have hτn : Tendsto (fun M : ℝ => τ (-M)) atTop (𝓝[<] r) := hτl.comp tendsto_neg_atTop_atBot
      have hA : ∀ᶠ M : ℝ in atTop, l.turn x2 ((-M : ℝ) : ℂ) + π = c.arg t2 (τ (-M)) := by
        filter_upwards [eventually_gt_atTop 0, hτn.eventually (Ioo_mem_nhdsLT ht2.2)] with M hM hM'
        have hM0 : -M < 0 := by linarith
        have e := hcal.2 t2 (by rw [hc.all]; trivial) (τ (-M)) (by rw [hc.all]; trivial) hM'.1 x2
          (show 0 < Side.left.sign * x2 by simp [Side.sign]; exact hx2n) (-M)
          (show 0 < Side.left.sign * -M by simpa [Side.sign] using hM) hfx2 (hτ (-M) hM0)
        have e0 : (Side.left.select π 0) = π := by
          simp [Side.select]
        rw [e, e0]
      have h := angle_limit (p := c) (F := F) hFP hd2 hls2 ht2 hne hc.cont.continuousAt hτn hA
      rw [hG2, ← hang2]
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with M hM
      have hM0 : -M < 0 := by linarith
      rw [← ex2]
      simp only [hΘ, hfx2]
      rw [show (-(M : ℂ)) = ((-M : ℝ) : ℂ) by push_cast; ring, hτ (-M) hM0]
      ring
  -- the two walls are on different sides
  have hopp : eb ≠ ec := by
    intro h
    rw [← h] at hsidec
    exact same_wall_side ha hb hc hbp hcp hab hac hVo hinj hbdry hfar hσ hσl hτ hτl hbs hcs hin
      hout sb sc hF hsideb hsidec
  have hdd : dc = db - π * chi k := by
    rw [hdb, hdc, hturns, hoff]
    ring
  have hlow_b : -π * chi k < eb.sign * db := htb.1.1
  have hlow_c : -π * chi k < ec.sign * dc := htc.1.1
  have zb : db = 0 → a.sameOut b u v := fun h =>
    out_of b v (htb.2.2.2.1.1 (by rw [h, mul_zero]))
  have zc : dc = 0 → a.sameOut c u r := fun h =>
    out_of c r (htc.2.2.2.1.1 (by rw [h, mul_zero]))
  have ecs : ec.sign = -eb.sign := by
    cases eb <;> cases ec <;> simp_all [Side.sign]
  rw [ecs, hdd] at hlow_c
  have int_low : ∀ i : ℤ, -π * chi k < (i : ℝ) * (π * chi k) → 0 ≤ i := by
    intro i h
    have h' : (-1 : ℝ) * (π * chi k) < (i : ℝ) * (π * chi k) := by linear_combination h
    have : (-1 : ℝ) < i := lt_of_mul_lt_mul_right h' hπχ.le
    have : (-1 : ℤ) < i := by exact_mod_cast this
    omega
  have sgn : eb.sign = 1 ∨ eb.sign = -1 := by
    cases eb <;> simp [Side.sign]
  constructor
  · rintro ⟨j, hj⟩
    set i : ℤ := n1 - m - j with hi
    have hdbi : db = (i : ℝ) * (2 * π * chi k) := by
      rw [hdb, hj, hi, hP]
      push_cast
      ring
    rcases sgn with s | s <;> rw [s] at hlow_b hlow_c <;> rw [hdbi] at hlow_b hlow_c
    · have h1 := int_low (2 * i) (by push_cast; linear_combination hlow_b)
      have h2 := int_low (1 - 2 * i) (by push_cast; linear_combination hlow_c)
      have : i = 0 := by omega
      exact zb (by rw [hdbi, this]; simp)
    · have h1 := int_low (-(2 * i)) (by push_cast; linear_combination hlow_b)
      have h2 := int_low (2 * i - 1) (by push_cast; linear_combination hlow_c)
      omega
  · rintro ⟨j, hj⟩
    set i : ℤ := n2 - m - j with hi
    have hdci : dc = (i : ℝ) * (2 * π * chi k) := by
      rw [hdc, hj, hi, hP]
      push_cast
      ring
    have hdbi : db = (i : ℝ) * (2 * π * chi k) + π * chi k := by
      rw [← hdci, hdd]
      ring
    rcases sgn with s | s <;> rw [s] at hlow_b hlow_c <;> rw [hdbi] at hlow_b hlow_c
    · have h1 := int_low (2 * i + 1) (by push_cast; linear_combination hlow_b)
      have h2 := int_low (-(2 * i)) (by push_cast; linear_combination hlow_c)
      have : i = 0 := by omega
      exact zc (by rw [hdci, this]; simp)
    · have h1 := int_low (-(2 * i + 1)) (by push_cast; linear_combination hlow_b)
      have h2 := int_low (2 * i) (by push_cast; linear_combination hlow_c)
      omega

end IGBlueprint.Lib.N34_4
