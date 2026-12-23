import IGBlueprint.Lib.N79_1PosStaEdg

/-!
# Step 1a of 79.1, `StartStep`: the law of the strip field in a half disc

`edge_equiv`: the law of `edgeField` and the law of the half-plane field with the data `edgeSteps`, in the half disc, have the same
null sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1PosSta

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1Edge (halfBall)

variable {I : AnnularCut} {c ε : ℝ}

/-- The angle term of `edgeField`. -/
def edgeArg (p : PairParameters) (I : AnnularCut) (ζ : ℂ) : ℝ :=
  γ p*(I.diskLift (-Complex.I*ζ)).im+chi p.q*I.diskTurn (-Complex.I*ζ)-π*chi p.q/2

/-- The half disc of twice the radius lies in the strip. -/
theorem in_strip (hε : 2*ε < I.modulus) {ζ : ℂ} (hζ : ζ ∈ points (halfBall (-c) (2*ε))) : -Complex.I*ζ ∈ I.openStrip := by
  obtain ⟨h1, h2⟩ := mem_half.1 hζ
  show (-Complex.I*ζ).re ∈ Ioo 0 I.modulus
  rw [turn_re]
  refine ⟨h2, ?_⟩
  have h3 := Complex.abs_im_le_norm (ζ - ((-c : ℝ) : ℂ))
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h3
  linarith [le_abs_self ζ.im]

theorem edge_diff (hI : I.marked) (hε : 2*ε < I.modulus) :
    DifferentiableOn ℂ (fun ζ => E I (-Complex.I*ζ)) (points (halfBall (-c) (2*ε))) :=
  (map_facts hI).1.comp (differentiable_id.const_mul _).differentiableOn fun _ => in_strip hε

theorem edge_inj (hI : I.marked) (hε : 2*ε < min π I.modulus) :
    InjOn (fun ζ => E I (-Complex.I*ζ)) (points (halfBall (-c) (2*ε))) := by
  have hm : 2*ε < I.modulus := hε.trans_le (min_le_right _ _)
  have hp : 2*ε < π := hε.trans_le (min_le_left _ _)
  intro ζ hζ ζ' hζ' h
  obtain ⟨j, hj⟩ := (map_facts hI).2.1 _ (in_strip hm hζ) _ (in_strip hm hζ') h
  have e := congrArg Complex.im hj
  rw [Complex.add_im, turn_im, turn_im] at e
  have e0 : (((j * (2 * π) : ℝ) : ℂ) * Complex.I).im = j * (2*π) := by
    rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
  rw [e0] at e
  have h1 := Complex.abs_re_le_norm (ζ - ((-c : ℝ) : ℂ))
  have h2 := Complex.abs_re_le_norm (ζ' - ((-c : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at h1 h2
  have h3 := abs_lt.1 (h1.trans_lt (mem_half.1 hζ).1)
  have h4 := abs_lt.1 (h2.trans_lt (mem_half.1 hζ').1)
  have hj0 : j = 0 := by
    by_contra hne
    have h5 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h6 : |(j : ℝ)| * (2*π) < 2*π := by
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos, abs_lt]
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    nlinarith [Real.two_pi_pos]
  rw [hj0] at hj
  have h7 : -Complex.I*ζ' = -Complex.I*ζ := by simpa using hj
  exact (mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h7).symm

theorem harmonic_turned {u : ℂ → ℝ} {U V : Set ℂ} (hu : InnerProductSpace.HarmonicOnNhd u V) (h : MapsTo (fun ζ => -Complex.I*ζ) U V) :
    InnerProductSpace.HarmonicOnNhd (fun ζ => u (-Complex.I*ζ)) U := fun ζ hζ =>
  N4_1.harmonicAt_comp (f := fun ζ => -Complex.I*ζ) (hu _ (h hζ)) (by fun_prop)

theorem edgeArg_harmonic (p : PairParameters) (hI : I.marked) (hε : 2*ε < I.modulus) :
    InnerProductSpace.HarmonicOnNhd (edgeArg p I) (points (halfBall (-c) (2*ε))) := by
  have hm : MapsTo (fun ζ => -Complex.I*ζ) (points (halfBall (-c) (2*ε))) I.openStrip := fun _ => in_strip hε
  have h1 := (harmonic_turned (turn_facts hI).2.1 hm).const_smul (c := γ p)
  have h2 := (harmonic_turned (turn_facts hI).2.2.1 hm).const_smul (c := chi p.q)
  have h3 : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => π*chi p.q/2) (points (halfBall (-c) (2*ε))) := fun z _ =>
    InnerProductSpace.harmonicAt_const _
  exact (h1.add h2).sub h3

/-- The mean of the field read in the half disc, minus the mean of the steps. -/
theorem edge_read (p : PairParameters) (hI : I.marked) (hε : 2*ε < I.modulus) {ζ : ℂ} (hζ : ζ ∈ points (halfBall (-c) (2*ε))) :
    I.physicalMean p (E I (-Complex.I*ζ)) - 1 * edgeArg p I ζ = I.regularMean p (-Complex.I*ζ) + γ p * ζ.re + π*chi p.q/2 := by
  have h := read_mean p hI (in_strip hε hζ)
  rw [turn_im] at h
  unfold edgeArg E
  linarith

theorem edge_equiv (p : PairParameters) (hI : I.marked) (h0 : 0 < ε) (hε : 2*ε < min π I.modulus) :
    Equivalent ((I.gaussian p).map fun h => I.edgeField p h c ε)
      ((I.edgeSteps p c ε).law.map (restrictField (halfDisc c ε))) := by
  have hm : 2*ε < I.modulus := hε.trans_le (min_le_right _ _)
  obtain ⟨hv, hval⟩ := edgeSteps_spec p I c ε
  set b := I.edgeSteps p c ε with hb
  obtain ⟨hM, ⟨B, hB⟩, hMl⟩ := N25_6Fin.mean_spec hv
  obtain ⟨-, -, ⟨B', hB'⟩, -⟩ := mean_spec p hI
  have hF : ((b.changes : Set ℝ) ∪ (fun y => -y) '' (jumps I ∩ Icc (c-2*ε) (c+2*ε))).Finite :=
    b.changes.finite_toSet.union ((jumps_finite I _ _).image _)
  have key := N79_1Edge.equivalent_halfBall (x := -c) (ρ := 2*ε) (ε := ε) (σ := 1) (U := I.window) (m := I.physicalMean p) (M := b.mean)
    (a := edgeArg p I) (f := fun ζ => E I (-Complex.I*ζ)) h0 (by linarith) hF (greenian_window hI) (harmonic_mean p hI)
    (edge_diff hI hm) (edge_inj hI hε) (fun ζ hζ => maps_window hI (in_strip hm hζ)) (edgeArg_harmonic p hI hm) hM
    (fun t _ K hK hKc => leaves hI t hK hKc) ?_ ?_
  · have e : ∀ h : Fld I.window, I.edgeField p h c ε =
        coordField (halfDisc c ε) (fun ζ => E I (-Complex.I*ζ)) (edgeArg p I) 1 h := fun h => by
      unfold AnnularCut.edgeField coordField
      congr 1
      funext ζ
      unfold edgeArg
      ring
    simp only [e]
    rw [halfDisc_eq]
    exact key
  · refine ⟨B' + |γ p| * (|c| + 2*ε) + |π*chi p.q/2| + B, fun ζ hζ => ?_⟩
    rw [edge_read p hI hm hζ]
    have h1 := hB' _ (in_strip hm hζ)
    have h2 := hB ζ (mem_half.1 hζ).2
    have h3 : |ζ.re| ≤ |c| + 2*ε := by
      have h4 := Complex.abs_re_le_norm (ζ - ((-c : ℝ) : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re] at h4
      have h5 := (mem_half.1 hζ).1
      have h6 := abs_add_le (ζ.re - -c) (-c)
      rw [sub_add_cancel, abs_neg] at h6
      linarith
    have h7 : |γ p * ζ.re| ≤ |γ p| * (|c| + 2*ε) := by rw [abs_mul]; gcongr
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h7)) le_rfl)) h2)
  · intro t ht htF
    rw [mem_union, not_or] at htF
    obtain ⟨h1, h2⟩ := htF
    have ht' := abs_lt.1 ht
    have hj : -t ∉ jumps I := fun h => h2 ⟨-t, ⟨h, by linarith [ht'.2], by linarith [ht'.1]⟩, neg_neg t⟩
    have hbt : b.value t = I.leftHeight p (-t) + π*chi p.q/2 := by
      rw [hval t h1, min_eq_right (by linarith [ht'.1]), max_eq_right (by linarith [ht'.2])]
    have a0 : Tendsto (fun ζ : ℂ => -Complex.I*ζ) (𝓝 (t : ℂ)) (𝓝 (((-t : ℝ) : ℂ) * Complex.I)) := by
      have h : Continuous fun ζ : ℂ => -Complex.I*ζ := by fun_prop
      have h3 := h.tendsto (t : ℂ)
      rwa [show -Complex.I*(t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring] at h3
    have hin : ∀ᶠ ζ in 𝓝[H] (t : ℂ), ζ ∈ points (halfBall (-c) (2*ε)) := by
      have h3 : ∀ᶠ ζ : ℂ in 𝓝 (t : ℂ), ‖ζ - ((-c : ℝ) : ℂ)‖ < 2*ε :=
        ((continuous_id.sub continuous_const).norm.tendsto (t : ℂ)).eventually_lt_const (by
          show ‖(t : ℂ) - ((-c : ℝ) : ℂ)‖ < 2*ε
          rw [← Complex.ofReal_sub, Complex.norm_real]; exact ht)
      filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with ζ h4 h5 using mem_half.2 ⟨h4, h5⟩
    have a1 := (mean_left p hI (y := -t) fun j => ⟨fun h => hj ⟨j, Or.inl h⟩, fun h => hj ⟨j, Or.inr h⟩⟩).comp
      (tendsto_nhdsWithin_iff.2 ⟨a0.mono_left nhdsWithin_le_nhds, hin.mono fun ζ => in_strip hm⟩)
    have a2 : Tendsto (fun ζ : ℂ => γ p * ζ.re) (𝓝[H] (t : ℂ)) (𝓝 (γ p * t)) := by
      have h : Continuous fun ζ : ℂ => γ p * ζ.re := by fun_prop
      have h3 := (h.tendsto (t : ℂ)).mono_left (nhdsWithin_le_nhds (s := H))
      simpa using h3
    have a3 := ((a1.add a2).add_const (π*chi p.q/2)).sub (hMl t h1)
    rw [hbt] at a3
    have e : I.leftHeight p (-t) + γ p * -t + γ p * t + π*chi p.q/2 - (I.leftHeight p (-t) + π*chi p.q/2) = 0 := by ring
    rw [e] at a3
    refine a3.congr' (hin.mono fun ζ hζ => ?_)
    show _ = I.physicalMean p (E I (-Complex.I*ζ)) - 1 * edgeArg p I ζ - b.mean ζ
    rw [edge_read p hI hm hζ]
    rfl

end IGBlueprint.Lib.N79_1PosSta
