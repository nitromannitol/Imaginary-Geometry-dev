import IGBlueprint.Lib.N11_4TgdTwo
import IGBlueprint.Lib.N11_4FirstQuads

/-! # Node 11.4, the readings of the alternative chord: the points and the weights

`Two.cum_eq`: two weights which are the same functions of the seen point are equal at corresponding points (one looks a little farther out, off the finitely many exceptions).
`Two.along`: the points along a way through the visible part. `Two.gates`: the points on the rails. -/

set_option autoImplicit false
open Set Filter Topology Metric Complex

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfr
open IGBlueprint.Lib.N11_4Rch (pt_half)

/-- What the two charts have in common at two points: the same end, or the same side and the same weight. -/
def Pair (w₀ w₁ : Side → ℝ → ℝ) (u v : Sph) : Prop :=
  (u = pt 0 ∧ v = pt 0) ∨ ∃ s : Side, ∃ a > 0, ∃ b > 0, u = realPt (s.sign * a) ∧ v = realPt (s.sign * b) ∧ w₀ s a = w₁ s b

/-- The points at which the weights are compared. -/
def Good (V₀ : Region) (P : Fin 2 → ℂ → Sph) (H C : Set Sph) (T : Side → Set Sph) : Set Sph :=
  {p | p ∈ C ∪ ⋃ s, T s ∧ p ∉ H ∧ (p ∈ closure (Up V₀ P H) ∨ ∃ i, p ∈ P i '' withRails)}

theorem inv_reg {f : SphereMap} {V : Region} (h : Extended f half V) {p : Sph} (hp : p ∈ V) : InverseOn f half p ∈ half ∧ f (InverseOn f half p) = p := by
  have : ∃ x, x ∈ half ∧ f x = p := by
    have h1 : p ∈ f '' half := h.1.2.2.1.image_eq.symm ▸ hp
    exact h1
  exact Classical.epsilon_spec this

namespace Two
variable {f₀ f₁ : SphereMap} {V₀ V₁ : Region} {P g₀ g₁ : Fin 2 → ℂ → Sph} {H C : Set Sph} {T : Side → Set Sph} {e : Sph} (h : Two f₀ f₁ V₀ V₁ P g₀ g₁ H C T e)
include h
variable {ψ : SphereMap} (c : ContinuousOn ψ (Sg f₀ V₁)) (eψ : ∀ q ∈ Sg f₀ V₁, f₁ (ψ q) = f₀ q) (mS : MapsTo ψ (Sg f₀ V₁) (closure half))
    (m : MapsTo ψ (half ∩ f₀ ⁻¹' V₁) half) (d : ∀ z, pt z ∈ half ∩ f₀ ⁻¹' V₁ → DifferentiableAt ℂ (localCoord ψ) z)
  {w₀ w₁ G : Side → ℝ → ℝ} {F : Finset ℝ} (r₀ : ∀ s r, ∀ᶠ r' in 𝓝[>] r, w₀ s r' = w₀ s r) (r₁ : ∀ s r, ∀ᶠ r' in 𝓝[>] r, w₁ s r' = w₁ s r)
  (hG : ∀ s r, 0 ≤ r → r ∉ F → G s r = w₁ s r)
  (val : ∀ s a b, 0 < a → 0 < b → f₀ (realPt (s.sign * a)) = f₁ (realPt (s.sign * b)) → f₀ (realPt (s.sign * a)) ∈ Good V₀ P H C T → w₀ s a = G s b)

include c eψ mS m d r₀ r₁ hG val in
/-- **The weights.** -/
theorem cum_eq {s : Side} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (S : realPt (s.sign * a) ∈ Sg f₀ V₁) (e' : ψ (realPt (s.sign * a)) = realPt (s.sign * b))
    (ev : ∀ᶠ r : ℝ in 𝓝 (s.sign * a), f₀ (realPt r) ∈ Good V₀ P H C T) : w₀ s a = w₁ s b := by
  obtain ⟨δ, hδ, k, kc, km, kh⟩ := mono_at h.c₀.ext h.c₁.ext c eψ mS m d S (by rw [e']; exact OnePoint.coe_ne_infty _)
    (ev.mono fun r hr hr' => disjoint_left.1 h.off₁ hr.1 hr')
  set I := Ioo (s.sign * a - δ) (s.sign * a + δ) with hI
  have I0 : s.sign * a ∈ I := ⟨by linarith, by linarith⟩
  have k0 : k (s.sign * a) = s.sign * b := rp_inj ((kh _ I0).2.symm.trans e')
  set κ : ℝ → ℝ := fun r => s.sign * k (s.sign * r) with hκ
  have cs : Continuous fun r : ℝ => s.sign * r := continuous_const.mul continuous_id
  have eI : ∀ᶠ r in 𝓝[>] a, s.sign * r ∈ I := (cs.continuousAt.eventually (isOpen_Ioo.mem_nhds I0)).filter_mono nhdsWithin_le_nhds
  have κa : κ a = b := by show s.sign * k (s.sign * a) = b; rw [k0, sgn_sgn]
  have tκ : Tendsto κ (𝓝[>] a) (𝓝[>] b) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : ContinuousAt k (s.sign * a) := kc.continuousAt (isOpen_Ioo.mem_nhds I0)
      have h2 : ContinuousAt κ a := continuousAt_const.mul (ContinuousAt.comp (f := fun r => s.sign * r) (g := k) h1 cs.continuousAt)
      have h3 := h2.tendsto; rw [κa] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [eI, self_mem_nhdsWithin] with r h1 h2
      have h2 : a < r := h2
      show b < s.sign * k (s.sign * r)
      rcases sgn s with l | l
      · have := km I0 h1 (by rw [l]; linarith)
        rw [k0, l] at this; rw [l]; linarith
      · have := km h1 I0 (by rw [l]; linarith)
        rw [k0, l] at this; rw [l]; linarith
  have eF : ∀ᶠ r in 𝓝[>] b, r ∉ F := by
    have h1 : IsClosed ((F : Set ℝ) \ {b}) := (F.finite_toSet.sdiff).isClosed
    have h2 : ((F : Set ℝ) \ {b})ᶜ ∈ 𝓝 b := h1.isOpen_compl.mem_nhds fun k => k.2 rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with r h1 h2 h3
    exact h1 ⟨h3, ne_of_gt (show b < r from h2)⟩
  have e1 : ∀ᶠ r in 𝓝[>] a, r ∈ Ioi a := self_mem_nhdsWithin
  have e2 : ∀ᶠ r in 𝓝[>] a, κ r ∈ Ioi b := tκ.eventually self_mem_nhdsWithin
  have e3 : ∀ᶠ r in 𝓝[>] a, f₀ (realPt (s.sign * r)) ∈ Good V₀ P H C T := (cs.continuousAt.eventually ev).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨h5, h6⟩, h7⟩ := ((((r₀ s a).and (tκ.eventually (r₁ s b))).and (tκ.eventually eF)).and eI).and ((e3.and e1).and e2) |>.exists
  have a1 : 0 < r := ha.trans h6
  have a2 : 0 < κ r := hb.trans h7
  have e2 : ψ (realPt (s.sign * r)) = realPt (s.sign * κ r) := by rw [(kh _ h4).2]; show _ = realPt (s.sign * (s.sign * _)); rw [sgn_sgn]
  rw [← h1, ← h2, ← hG s _ a2.le h3]
  exact val s r (κ r) a1 a2 (by rw [← e2, eψ _ (kh _ h4).1]) h5

include c eψ mS m d r₀ r₁ hG val in
/-- **The weights at the gates.** -/
theorem gate_pair {i : Fin 2} {z : ℂ} (hz : z ∈ withRails \ rect) : Pair w₀ w₁ (g₀ i z) (g₁ i z) := by
  obtain ⟨s, a, a0, b, b0, e0, e1⟩ := h.rail c eψ mS m d hz (i := i)
  refine Or.inr ⟨s, a, a0, b, b0, e0, e1, h.cum_eq c eψ mS m d r₀ r₁ hG val a0 b0 (e0 ▸ h.gate_sg hz.1) (by rw [← e0, ← e1]; exact h.gate_psi c eψ m hz.1) ?_⟩
  filter_upwards [(gate_nbr (h.c₀.cont i) (h.c₀.inj i) (h.c₀.maps i) (h.c₀.gr i) hz.1).2 _ e0] with r ⟨z', hz', er⟩
  have h1 : f₀ (realPt r) = P i z' := by rw [← er, h.c₀.eq i z' hz'.1]
  rw [h1]
  exact ⟨h.rl i z' hz', disjoint_left.1 (h.c₀.offH i) ⟨z', hz'.1, rfl⟩, Or.inr ⟨i, z', hz'.1, rfl⟩⟩

omit h in
theorem inv_lim {f : SphereMap} {V : Region} {g : Fin 2 → ℂ → Sph} {H C : Set Sph} {e : Sph} (h : Ch f V P g H C e) {i : Fin 2} {z : ℂ} (hz : z ∈ withRails) {u : Sph}
    (hu : Tendsto (fun n => InverseOn f half (P i (inner n z))) atTop (𝓝 u)) : u = g i z := by
  have h1 : (fun n => InverseOn f half (P i (inner n z))) = fun n => g i (inner n z) := by
    funext n
    have hr := inner_mem hz n
    have h2 := inv_reg h.ext (h.P_rect (i := i) hr)
    exact h.ext.1.2.2.1.injOn h2.1 (h.maps i hr) (h2.2.trans (h.eq i _ (rect_sub hr)).symm)
  rw [h1] at hu
  exact tendsto_nhds_unique hu (((h.cont i) z hz).tendsto.comp ((tendsto_inner hz).mono_right (nhdsWithin_mono _ rect_sub)))

include r₀ r₁ hG val in
/-- **The rails.** -/
theorem gates {i : Fin 2} {z : ℂ} (hz : z ∈ withRails \ rect) {u v : Sph} (hu : Tendsto (fun n => InverseOn f₀ half (P i (inner n z))) atTop (𝓝 u))
    (hv : Tendsto (fun n => InverseOn f₁ half (P i (inner n z))) atTop (𝓝 v)) : Pair w₀ w₁ u v := by
  obtain ⟨ψ, c, eψ, mS, m, -, d⟩ := chg h.c₀.ext h.c₀.sub h.c₁.ext h.c₁.sub
  rw [inv_lim h.c₀ hz.1 hu, inv_lim h.c₁ hz.1 hv]
  exact h.gate_pair c eψ mS m d r₀ r₁ hG val hz

include r₀ r₁ hG val in
/-- **The points along a way through the visible part.** -/
theorem along {l : Filter Sph} [l.NeBot] (hl : l ≤ 𝓟 (Up V₀ P H)) {u v p : Sph} (hu : u ∈ closure half \ half) (hv : v ∈ closure half \ half) (hp : p ∉ H)
    (lp : Tendsto id l (𝓝 p)) (lu : Tendsto (InverseOn f₀ half) l (𝓝 u)) (lv : Tendsto (InverseOn f₁ half) l (𝓝 v)) : Pair w₀ w₁ u v := by
  obtain ⟨ψ, c, eψ, mS, m, -, d⟩ := chg h.c₀.ext h.c₀.sub h.c₁.ext h.c₁.sub
  have inU : ∀ᶠ q in l, q ∈ Up V₀ P H := le_principal_iff.1 hl
  have UV₀ : Up V₀ P H ⊆ V₀ := Ch.up_sub.trans sdiff_subset
  have lu' : Tendsto (InverseOn f₀ half) l (𝓝[closure half] u) :=
    tendsto_nhdsWithin_iff.2 ⟨lu, inU.mono fun q hq => subset_closure (inv_reg h.c₀.ext (UV₀ hq)).1⟩
  have lv' : Tendsto (InverseOn f₁ half) l (𝓝[closure half] v) :=
    tendsto_nhdsWithin_iff.2 ⟨lv, inU.mono fun q hq => subset_closure (inv_reg h.c₁.ext (h.upV₁ hq)).1⟩
  have fu : f₀ u = p := tendsto_nhds_unique (((h.c₀.ext.2 u hu.1).tendsto.comp lu').congr' (inU.mono fun q hq => (inv_reg h.c₀.ext (UV₀ hq)).2)) lp
  have fv : f₁ v = p := tendsto_nhds_unique (((h.c₁.ext.2 v hv.1).tendsto.comp lv').congr' (inU.mono fun q hq => (inv_reg h.c₁.ext (h.upV₁ hq)).2)) lp
  have cu : u ∈ closure (half ∩ f₀ ⁻¹' Up V₀ P H) := mem_closure_of_tendsto lu (inU.mono fun q hq =>
    ⟨(inv_reg h.c₀.ext (UV₀ hq)).1, by rw [mem_preimage, (inv_reg h.c₀.ext (UV₀ hq)).2]; exact hq⟩)
  -- the change of charts takes one limit to the other one
  have psi : u ∈ Sg f₀ V₁ → ψ u = v := fun S => by
    refine tendsto_nhds_unique (((c u S).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨lu, ?_⟩)).congr' ?_) lv
    · refine inU.mono fun q hq => ⟨subset_closure (inv_reg h.c₀.ext (UV₀ hq)).1, ?_⟩
      have h1 : InverseOn f₀ half q ∈ half ∩ f₀ ⁻¹' V₁ := ⟨(inv_reg h.c₀.ext (UV₀ hq)).1, by rw [mem_preimage, (inv_reg h.c₀.ext (UV₀ hq)).2]; exact h.upV₁ hq⟩
      exact mem_nhdsWithin_of_mem_nhds (mem_of_superset ((pre_open h.c₀.ext h.c₁.ext.1.2.1.1).mem_nhds h1) fun z hz => hz.2)
    · refine inU.mono fun q hq => ?_
      have i0 := inv_reg h.c₀.ext (UV₀ hq)
      have i1 := inv_reg h.c₁.ext (h.upV₁ hq)
      have h1 : InverseOn f₀ half q ∈ half ∩ f₀ ⁻¹' V₁ := ⟨i0.1, by rw [mem_preimage, i0.2]; exact h.upV₁ hq⟩
      refine h.c₁.ext.1.2.2.1.injOn (m h1) i1.1 ?_
      show f₁ (ψ _) = _
      rw [eψ _ ⟨subset_closure h1.1, mem_nhdsWithin_of_mem_nhds (mem_of_superset ((pre_open h.c₀.ext h.c₁.ext.1.2.1.1).mem_nhds h1) fun z hz => hz.2)⟩, i0.2, i1.2]
  rcases N11_4Sqq.two_cases hu.1 hu.2 with rfl | ⟨y, rfl⟩
  · exact absurd (by rw [← fu, h.c₀.pol]; exact h.c₀.eH) hp
  by_cases y0 : y = 0
  · subst y0
    rw [rp0] at fu ⊢
    exact Or.inl ⟨rfl, h.c₁.uniq v hv.1 (by rw [fv, ← fu, h.tips])⟩
  by_cases k : ∃ j, realPt y ∈ g₀ j '' transverse
  · obtain ⟨j, w, hw, ew⟩ := k
    have hwr : w ∈ withRails \ rect := ⟨trans_sub hw, fun k => real_off y (ew ▸ h.c₀.maps j k)⟩
    have h1 := psi (ew ▸ h.gate_sg hwr.1)
    rw [← ew, h.gate_psi c eψ m hwr.1] at h1
    rw [← ew, ← h1]
    exact h.gate_pair c eψ mS m d r₀ r₁ hG val hwr
  · push Not at k
    have hH : f₀ (realPt y) ∉ H := fu ▸ hp
    have hg := h.c₀.vis cu k hH
    have S : realPt y ∈ Sg f₀ V₁ := ⟨real_cl _, hg.mono fun z hz => h.upV₁ hz⟩
    have h1 := psi S
    obtain ⟨s, a, a0, rfl⟩ := side_of y0
    obtain ⟨b, b0, eb⟩ := h.side c eψ mS m d a0 hg hH
    refine Or.inr ⟨s, a, a0, b, b0, rfl, h1.symm.trans eb, h.cum_eq c eψ mS m d r₀ r₁ hG val a0 b0 S eb ?_⟩
    exact (h.germ_ev hg hH).mono fun r hr => ⟨hr.2.2, hr.2.1, Or.inl hr.1⟩

end Two

end IGBlueprint.Lib.N11_4Tgd
