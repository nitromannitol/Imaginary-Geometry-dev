import IGBlueprint.Lib.N11_4SqhGeo

/-! # Node 11.4, the middle of a walk: the change of charts after a part of the path is a side of a crosscut

`psi_in`: if the path leaves the gate, the change of charts is a chart of the side of the end of the gate (`Sd`). `psi_hid`: if it hides the gate, the change of charts is a scaling. -/

set_option autoImplicit false
open Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N11_4Sqd (Low Top cutPart Inn)
open IGBlueprint.Lib.N11_4Sqa (Lg Fr Sd arc)
open IGBlueprint.Lib.N11_4Arw (NormalI normalI_unique)
open IGBlueprint.Lib.N9_3Fin (Cht)

variable {far : Bool} {N : ℕ} {B δ : ℝ} {g : ℂ → Sph} {E : Comparison 1} {Λ : ℂ → Sph} {h : SphereMap} {P : Set Sph} {Z : SphereMap} {u : Word}
  {P' : Set Sph} {Z' : SphereMap} {u' : Word}

/-- Two charts of one region with the same values at `0`, at the pole and a common value on the unit circle. -/
theorem same_chart {ψ φ : SphereMap} (hψ : Extended ψ half (ψ '' half)) (hu : MapsTo ψ half half) (hφ : Cht φ) (hi : φ '' half = ψ '' half)
    (h0 : ψ (pt 0) = φ (pt 0)) (hp : ψ pole = φ pole) {p : ℂ} (n1 : ‖p‖ = 1) (n2 : 0 < p.im) (e : φ (pt p) = ψ (pt Complex.I)) : EqOn ψ φ (closure half) := by
  have hs : ψ '' half ⊆ half := hu.image_subset
  have ext : Extended φ half (ψ '' half) := by
    refine ⟨⟨N1_2.isRegion_half, hψ.1.2.1, hi ▸ (hφ.inj.mono subset_closure).bijOn_image, hφ.cont.mono subset_closure, fun z hz _ => ?_⟩, hφ.cont⟩
    have hz' : z ∈ H := by obtain ⟨w, hw, k⟩ := hz; exact OnePoint.coe_injective k ▸ hw
    exact (hφ.diff z hz').differentiableAt (N1_1.isOpen_H.mem_nhds hz')
  have hI : pt Complex.I ∈ half := ⟨_, show (0 : ℝ) < Complex.I.im by simp, rfl⟩
  obtain ⟨w, hw, k⟩ := hu hI
  refine normalI_unique (u := w) hs ⟨hψ, h0, hp, Complex.I, by simp, by simp, k.symm⟩ ⟨ext, rfl, rfl, p, n2, n1, e.trans k.symm⟩ ?_ ?_
  · exact localAt_of_unique ext N11_4.zero_mem_closure_half fun v hv k => hφ.inj hv N11_4.zero_mem_closure_half k
  · exact localAt_of_unique ext N4_5.pole_mem_closure_half fun v hv k => hφ.inj hv N4_5.pole_mem_closure_half k

theorem psi_im (H : Bs far N B δ g E Λ h P Z u P' Z' u') {ψ : SphereMap} (hu : MapsTo ψ half half) (e : EqOn (Z ∘ ψ) (h ∘ Z') (closure half)) :
    ψ '' half = {q ∈ half | Z q ∈ cutPart E Λ} := by
  apply subset_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨hu hp, ?_⟩
    rw [show Z (ψ p) = (h ∘ Z') p from e (subset_closure hp)]; exact (H.im_cut ⟨p, hp, rfl⟩).2
  · rintro q ⟨hq, k⟩
    obtain ⟨p, hp, k'⟩ := H.im_eq.symm.subset ⟨⟨q, hq, rfl⟩, k⟩
    exact ⟨p, hp, H.S.injH (hu hp) hq ((e (subset_closure hp)).trans k')⟩

/-- **The path leaves the gate.** -/
theorem psi_in (H : Bs far N B δ g E Λ h P Z u P' Z' u') (hi : Λ '' Inn ⊆ Z '' half) : ∃ (G : ℂ → Sph) (ψ : SphereMap) (S : Set ℝ) (κ : ℝ → ℝ),
    Lg G ∧ EqOn (Z ∘ G) Λ long ∧ Sd far (G '' arc 4) (G ⟨4, 1/2⟩) ψ S κ ∧ EqOn (Z ∘ ψ) (h ∘ Z') (closure half) ∧ ψ '' half = Fr G ∪ G '' rect := by
  obtain ⟨G, L, hG⟩ := H.exists_gate hi
  obtain ⟨φ, f1, f2, f3, f4⟩ := H.exists_psi
  have ln : ∀ x c : ℝ, |x| ≤ 4 → c = 0 ∨ c = 1 → ∃ v : ℝ, v ≠ 0 ∧ G ⟨x, c⟩ = realPt v := fun x c hx hc =>
    L.line _ ⟨hx, by rcases hc with rfl | rfl <;> norm_num⟩ hc
  obtain ⟨a, a0, ea⟩ := ln 0 0 (by norm_num) (.inl rfl)
  obtain ⟨b, b0, eb⟩ := ln 0 1 (by norm_num) (.inr rfl)
  obtain ⟨a', -, ea'⟩ := ln 4 0 (by norm_num) (.inl rfl)
  obtain ⟨b', -, eb'⟩ := ln 4 1 (by norm_num) (.inr rfl)
  have hz := H.fr_zero L hG
  obtain ⟨s1, s2⟩ := L.far_sign a0 b0 ea eb hz (H.fr_pole L hG)
  have k1 := L.sign (.inl rfl) (by norm_num) (by norm_num) ea ea'
  have k2 := L.sign (.inr rfl) (by norm_num) (by norm_num) eb eb'
  have k3 : 0 < (a * b) * (a' * b') := by have := mul_pos k1 k2; linarith [show a * a' * (b * b') = (a * b) * (a' * b') by ring]
  obtain ⟨ψ₀, S, κ, Q⟩ := L.arc_side (far := far) N11_4Sqa.four_four ea' eb' (fun e => (pos_iff_pos_of_mul_pos k3).1 (s1 e))
    (fun e => (neg_iff_neg_of_mul_pos k3).1 (s2 e))
  have im : ψ₀ '' half = φ '' half := by
    rw [L.wide hz Q, psi_im H f2 f3]
    ext q
    constructor
    · intro hq
      have hh : q ∈ half := by
        rcases hq with k | ⟨z, hz, rfl⟩
        · exact (connectedComponentIn_subset _ _ k).1
        · exact L.up z (N11_4Sqa.rect_strip hz)
      exact ⟨hh, (H.cut_iff L hG hh).1 hq⟩
    · exact fun hq => (H.cut_iff L hG hq.1).2 hq.2
  have hI : pt Complex.I ∈ half := ⟨_, show (0 : ℝ) < Complex.I.im by simp, rfl⟩
  obtain ⟨ψ, κ', Q', im', p, n1, n2, e⟩ := Q.norm (q := φ (pt Complex.I)) (im ▸ ⟨_, hI, rfl⟩)
  have hpc : pole ∈ closure half := N4_5.pole_mem_closure_half
  have e4 : (Z ∘ φ) pole = h pole := by rw [f3 hpc]; show h (Z' pole) = _; rw [H.S'.top]
  have hp : φ pole = ψ pole := by
    have hc : φ pole ∈ closure half := closure_mono f2.image_subset (f1.2.image_closure ⟨_, hpc, rfl⟩)
    cases hf : far with
    | false =>
      rw [Q'.topF hf]
      exact H.S.top1 _ hc (e4.trans (H.hT.near H.hv H.hs hf))
    | true =>
      rw [Q'.topT hf]
      have m : (⟨4, 1/2⟩ : ℂ) ∈ N11_4Sqb.strip := ⟨by norm_num, by norm_num⟩
      refine H.S.uniq hc (L.up _ m) ?_
      rw [show Z (φ pole) = _ from e4, H.hT.away H.hv H.hs H.hL hf]; exact (hG (N11_4Sqb.strip_sub m)).symm
  have key := same_chart f1 f2 Q'.cht (im'.trans im) (f4.trans Q'.zero.symm) hp n1 n2 e
  refine ⟨G, ψ, S, κ', L, hG, Q', fun q hq => ?_, L.wide hz Q'⟩
  rw [← f3 hq]; show Z (ψ q) = Z (φ q); rw [key hq]

/-- **The path hides the gate.** -/
theorem psi_hid (H : Bs far N B δ g E Λ h P Z u P' Z' u') (hd : Disjoint (Λ '' Inn) (Z '' half)) : ∃ r : ℝ, 0 < r ∧
    EqOn (Z ∘ N17_2Chart.aff r 0) (h ∘ Z') (closure half) := by
  obtain ⟨φ, f1, f2, f3, f4⟩ := H.exists_psi
  obtain ⟨hf, hh⟩ := H.hidden hd
  have hI : pt Complex.I ∈ half := ⟨_, show (0 : ℝ) < Complex.I.im by simp, rfl⟩
  obtain ⟨z, hz, k⟩ := f2 hI
  have hz' : 0 < z.im := hz
  have hz0 : z ≠ 0 := fun e => by rw [e] at hz'; simp at hz'
  have r0 : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have cA : Cht (N17_2Chart.aff ‖z‖ 0) := (N7_3Fin.Emb.aff r0 0).cht
  have Apt : ∀ w : ℂ, N17_2Chart.aff ‖z‖ 0 (pt w) = pt (‖z‖ * w) := fun w => by rw [N17_2Chart.aff_pt, Complex.ofReal_zero, add_zero]
  have im1 : N17_2Chart.aff ‖z‖ 0 '' half = half := by
    refine cA.up.image_subset.antisymm ?_
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨pt ((‖z‖⁻¹ : ℝ) * w), ⟨_, ?_, rfl⟩, ?_⟩
    · show 0 < (((‖z‖⁻¹ : ℝ) : ℂ) * w).im
      rw [Complex.im_ofReal_mul]
      exact mul_pos (inv_pos.2 r0) hw
    · rw [Apt, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ r0.ne', Complex.ofReal_one, one_mul]
  have im2 : φ '' half = half := by
    refine f2.image_subset.antisymm fun q hq => ?_
    have : Z q ∈ (h ∘ Z') '' half := hh ▸ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, k'⟩ := this
    exact ⟨p, hp, H.S.injH (f2 hp) hq ((f3 (subset_closure hp)).trans k')⟩
  have hpc : pole ∈ closure half := N4_5.pole_mem_closure_half
  have e4 : (Z ∘ φ) pole = h pole := by rw [f3 hpc]; show h (Z' pole) = _; rw [H.S'.top]
  have hp : φ pole = N17_2Chart.aff ‖z‖ 0 pole := H.S.top1 _ (closure_mono f2.image_subset (f1.2.image_closure ⟨_, hpc, rfl⟩)) (e4.trans (H.hT.near H.hv H.hs hf))
  have key := same_chart f1 f2 cA (im1.trans im2.symm) (f4.trans (by rw [Apt, mul_zero])) hp (p := z / ‖z‖) (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg r0.le, div_self r0.ne']) (by rw [Complex.div_ofReal_im]; exact div_pos hz' r0) (by
    rw [Apt, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 r0.ne')]; exact k)
  refine ⟨‖z‖, r0, fun q hq => ?_⟩
  rw [← f3 hq]; show Z _ = Z (φ q); rw [key hq]

end IGBlueprint.Lib.N11_4Sqh
