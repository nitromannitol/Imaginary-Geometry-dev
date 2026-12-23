import IGBlueprint.Lib.S2_N11_4FrWCut
import IGBlueprint.Lib.N10_7FinZp

/-!
# Node 11.4, the uniform gate: a good chart is a chart in the sense of `Zp`

`zp_of_good`: the chart of a good chord is injective on the open half plane, no point of the line goes into its region,
and no point is the image of a segment of the line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N11_4Rga

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4FrW
open IGBlueprint.Lib.N10_7Fin (Zp)
open QuantumZipper (H Hbar)

variable {d : ChordData}

theorem mem_half {z : ℂ} : pt z ∈ half ↔ 0 < z.im :=
  ⟨fun ⟨_, hw, h⟩ => OnePoint.coe_injective h ▸ hw, fun h => ⟨z, h, rfl⟩⟩

theorem mem_cl {z : ℂ} (h : 0 ≤ z.im) : pt z ∈ closure half := N6_1.pt_mem_closure_half' h

theorem im_cl {z : ℂ} (h : pt z ∈ closure half) : 0 ≤ z.im := N6_3Fin.closure_half_coe h

theorem f_ne_pole (hd : d.good) {z : ℂ} (hz : 0 < z.im) : d.f (pt z) ≠ pole := fun h =>
  N17_2Comp.pole_not_mem_half (h ▸ hd.2.2 (mem_image_of_mem _ (mem_half.2 hz)))

theorem f_eq (hd : d.good) {z : ℂ} (hz : 0 < z.im) : d.f (pt z) = pt (localCoord d.f z) := by
  have h := f_ne_pole hd hz
  show d.f (pt z) = pt (value (d.f (pt z)))
  revert h
  generalize d.f (pt z) = p
  induction p using OnePoint.rec with
  | infty => exact fun h => absurd rfl h
  | coe w => exact fun _ => rfl

theorem f_diff (hd : d.good) : DifferentiableOn ℂ (localCoord d.f) H := fun z hz =>
  (hd.2.1.1.2.2.2.2 z (mem_half.2 hz) (f_ne_pole hd hz)).differentiableWithinAt

theorem f_im (hd : d.good) {z : ℂ} (hz : 0 < z.im) : 0 < (localCoord d.f z).im :=
  mem_half.1 (f_eq hd hz ▸ hd.2.2 (mem_image_of_mem _ (mem_half.2 hz)))

/-- A connected set of finite points over one point is a point. -/
theorem fib_fin (hd : d.good) {C : Set ℂ} (hC : IsPreconnected C) (hCH : C ⊆ Hbar) {y : Sph} (h : ∀ z ∈ C, d.f (pt z) = y) :
    C.Subsingleton := by
  have hin : InjOn d.f half := hd.2.1.1.2.2.1.injOn
  have hcl : ∀ z : ℂ, 0 ≤ z.im → d.f (pt z) ∈ closure half := fun z hz => f_closure hd (mem_cl hz)
  refine InteractingSLE.subsingleton_of_isPreconnected_of_forall_eq (F := fun z => mob I (d.f (pt z))) (c := mob I y)
    ?_ ?_ ?_ ?_ hC hCH fun z hz => by simp only [h z hz]
  · have h1 : ∀ z ∈ H, HasDerivAt (localCoord d.f) (deriv (localCoord d.f) z) z := fun z hz =>
      ((f_diff hd).differentiableAt (N1_1.isOpen_H.mem_nhds hz)).hasDerivAt
    intro z hz
    have hi := f_im hd hz
    have hne : localCoord d.f z - conj I ≠ 0 := fun e => by
      have := congrArg Complex.im e
      simp at this
      linarith
    have h2 : DifferentiableAt ℂ (fun w => (localCoord d.f w - I) / (localCoord d.f w - conj I)) z :=
      ((h1 z hz).differentiableAt.sub_const _).div ((h1 z hz).differentiableAt.sub_const _) hne
    refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [N1_1.isOpen_H.mem_nhds hz] with w hw
    show mob I (d.f (pt w)) = _
    rw [f_eq hd hw, mob_pt]
  · exact dsc_cont.comp (hd.2.1.2.comp OnePoint.continuous_coe.continuousOn fun z hz => mem_cl hz) fun z hz => hcl z hz
  · intro z hz w hw e
    exact OnePoint.coe_injective (hin (mem_half.2 hz) (mem_half.2 hw) (dsc_inj (hcl z (le_of_lt hz)) (hcl w (le_of_lt hw)) e))
  · rintro x hx ⟨w, hw, e⟩
    have e1 := dsc_inj (hcl w (le_of_lt hw)) (hcl x hx.ge) e
    refine bd_off hd (mem_cl hx.ge) (fun h => (mem_half.1 h).ne' hx) ?_
    exact e1 ▸ mem_image_of_mem _ (mem_half.2 hw)

/-- **The chart of a good chord.** -/
theorem zp_of_good (hd : d.good) : Zp d.f where
  cont := hd.2.1.2
  injh := hd.2.1.1.2.2.1.injOn
  up := fun p hp => hd.2.2 (mem_image_of_mem _ hp)
  diff := f_diff hd
  uni := fun p hp q hq e => by
    by_contra hne
    by_cases h : p ∈ half
    · exact hne (hd.2.1.1.2.2.1.injOn h hq e)
    · exact bd_off hd hp h (e ▸ mem_image_of_mem _ hq)
  fib := fun y t ht htc => by
    have hte : ∀ p ∈ t, d.f p = y := fun p hp => (ht hp).2
    by_cases hpole : pole ∈ t
    · have hall : ∀ p ∈ t, p = pole := by
        intro p hp
        by_contra hne
        have hreal : ∀ z : ℂ, pt z ∈ t → z.im = 0 := fun z hz => by
          refine le_antisymm (not_lt.1 fun h => ?_) (im_cl (ht hz).1)
          exact bd_off hd (ht hpole).1 N17_2Comp.pole_not_mem_half
            ((hte _ hpole).trans (hte _ hz).symm ▸ mem_image_of_mem _ (mem_half.2 h))
        induction p using OnePoint.rec with
        | infty => exact hne rfl
        | coe z0 =>
          have hz0 := hreal z0 hp
          have hsg : ∀ a b : ℝ, a < b → (∀ x ∈ Icc a b, pt (x : ℂ) ∈ t) → False := fun a b hab h => by
            have h1 := fib_fin hd (C := (fun x : ℝ => (x : ℂ)) '' Icc a b)
              (isPreconnected_Icc.image _ continuous_ofReal.continuousOn)
              (by rintro _ ⟨x, -, rfl⟩; show 0 ≤ (x : ℂ).im; simp) (y := y)
              (by rintro _ ⟨x, hx, rfl⟩; exact hte _ (h x hx))
            exact hab.ne (ofReal_injective (h1 ⟨a, left_mem_Icc.2 hab.le, rfl⟩ ⟨b, right_mem_Icc.2 hab.le, rfl⟩))
          obtain ⟨r1, h1, h1'⟩ : ∃ x ∈ Icc z0.re (z0.re + 1), pt (x : ℂ) ∉ t := by
            by_contra! h
            exact hsg _ _ (by linarith) h
          obtain ⟨r2, h2, h2'⟩ : ∃ x ∈ Icc (z0.re - 1) z0.re, pt (x : ℂ) ∉ t := by
            by_contra! h
            exact hsg _ _ (by linarith) h
          have ez : (z0.re : ℂ) = z0 := Complex.ext (ofReal_re _) (by rw [ofReal_im, hz0])
          have g1 : z0.re < r1 := lt_of_le_of_ne h1.1 fun e => h1' (by rw [← e, ez]; exact hp)
          have g2 : r2 < z0.re := lt_of_le_of_ne h2.2 fun e => h2' (by rw [e, ez]; exact hp)
          have hU : IsOpen (pt '' {z : ℂ | r2 < z.re ∧ z.re < r1}) := OnePoint.isOpenMap_coe _
            ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const))
          have hK : IsCompact (Icc r2 r1 ×ℂ Icc (-1) 1) := isCompact_Icc.reProdIm isCompact_Icc
          have hV := (hK.image OnePoint.continuous_coe).isClosed.isOpen_compl
          have hcov : t ⊆ pt '' {z : ℂ | r2 < z.re ∧ z.re < r1} ∪ (pt '' (Icc r2 r1 ×ℂ Icc (-1) 1))ᶜ := by
            intro q hq
            by_cases hqK : q ∈ pt '' (Icc r2 r1 ×ℂ Icc (-1) 1)
            · obtain ⟨w, hw, rfl⟩ := hqK
              have ew : (w.re : ℂ) = w := Complex.ext (ofReal_re _) (by rw [ofReal_im, hreal w hq])
              refine Or.inl ⟨w, ⟨lt_of_le_of_ne hw.1.1 fun e => h2' ?_, lt_of_le_of_ne hw.1.2 fun e => h1' ?_⟩, rfl⟩
              · rw [e, ew]; exact hq
              · rw [← e, ew]; exact hq
            · exact Or.inr hqK
          obtain ⟨q, hq, hqU, hqV⟩ := htc _ _ hU hV hcov ⟨pt z0, hp, z0, ⟨g2, g1⟩, rfl⟩
            ⟨pole, hpole, by rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty _ e⟩
          obtain ⟨w, hw, rfl⟩ := hqU
          exact hqV ⟨w, ⟨⟨hw.1.le, hw.2.le⟩, by simp [hreal w hq]⟩, rfl⟩
      exact fun p hp q hq => (hall p hp).trans (hall q hq).symm
    · have hC : IsPreconnected (pt ⁻¹' t) := by
        refine htc.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenMap_coe fun p hp => ?_
        induction p using OnePoint.rec with
        | infty => exact absurd hp hpole
        | coe z => exact ⟨z, rfl⟩
      have h1 := fib_fin hd hC (fun z hz => im_cl (ht hz).1) fun z hz => hte _ hz
      intro p hp q hq
      induction p using OnePoint.rec with
      | infty => exact absurd hp hpole
      | coe z =>
        induction q using OnePoint.rec with
        | infty => exact absurd hq hpole
        | coe w => exact congrArg pt (h1 hp hq)

end IGBlueprint.Lib.N11_4Rga
