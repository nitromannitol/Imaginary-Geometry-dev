import MoT.S08FI
import MoT.S08FG

/-!
# Piece 8f, part J: the chart in the half-plane is a good chart, and the chord case

`goodH`: the moving strip of piece 8b belongs to the curve and the force which are read from the driver after `v`.
`chart_chord`: the Borel functions of the driver, for each excursion, chart and cut.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory IGBlueprint IGBlueprint.Lib
open QuantumZipper (fwdMap fwdMapInv fwdHull)
open scoped Real NNReal

namespace MoT.S08F
open Anc8 S08A S08E S08B

/-- Points of the half-plane close to a real point. -/
def betaH (V : ℂ) (n : ℕ) : ℂ := V + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I

theorem measurable_betaH (n : ℕ) : Measurable fun V => betaH V n := measurable_id.add_const _

theorem betaH_mem (r : ℝ) (n : ℕ) : betaH (r : ℂ) n ∈ H := by
  show 0 < (betaH (r : ℂ) n).im
  rw [betaH, Complex.add_im, Complex.ofReal_im, zero_add]; exact small_im n

theorem betaH_lim (V : ℂ) : Tendsto (betaH V) atTop (𝓝 V) := by
  have h := (tendsto_const_nhds (x := V)).add (small_tendsto.mono_right nhdsWithin_le_nhds)
  rwa [add_zero] at h

variable {a : Stage} {T : ℝ≥0} {g : ArcGap a T} {ψ : ℂ → ℂ} {x y : ℝ → ℝ} {v : ℝ≥0}

theorem ahead_mem (C : S08B.Cut a g ψ x y v) {t : ℝ≥0} (ht : t ∈ Ioo v g.1.2) : ahead a v t ∈ H := centered_mem C.ch (C.out_ahead ht)

theorem ofReal_notMem (r : ℝ) : (r : ℂ) ∉ H := fun h => by
  have h : 0 < (r : ℂ).im := h
  simp at h

/-- The only way in the strip to a point of the future curve. -/
theorem ultra_ahead (C : S08B.Cut a g ψ x y v) {t : ℝ≥0} (ht : t ∈ Ioo v g.1.2) (𝒰 : Ultrafilter ℂ) (hS : S ∈ 𝒰)
    (hF : Tendsto (strip a ψ x v) 𝒰 (𝓝 (ahead a v t))) : (𝒰 : Filter ℂ) ≤ edge (x t - x v) 0 := by
  have hreal : ∀ {l : Filter ℂ} {r : ℝ}, (𝒰 : Filter ℂ) ≤ l → ¬ Tendsto (strip a ψ x v) l (𝓝 (r : ℂ)) := fun hl h => by
    have h1 := tendsto_nhds_unique (h.mono_left hl) hF
    exact ofReal_notMem _ (h1 ▸ ahead_mem C ht)
  rcases strip_ultra 𝒰 hS with ⟨z, hz, h⟩ | ⟨X, h | h⟩ | h | h
  · have h1 := tendsto_nhds_unique (((C.diff.continuousOn.continuousAt (isOpen_S.mem_nhds hz)).tendsto).mono_left h) hF
    obtain ⟨w, -, he⟩ := C.isComp
    have h2 : strip a ψ x v z ∈ H \ ahead a v '' Ioo v g.1.2 := connectedComponentIn_subset _ _ (he ▸ mem_image_of_mem _ hz)
    exact absurd ⟨t, ht, h1.symm⟩ h2.2
  · obtain ⟨s, hs, hX⟩ := run_time C.ch g C.arc (X + x v)
    have hX' : X = x s - x v := by rw [hX]; ring
    obtain ⟨ζ, -, h1, h2⟩ := lim_centered C.ch (v_pos C.ch g C.mem) (connBasis_edge _ _) (S_mem_edge _ _) C.cont' (fun z hz => C.out hz)
      (hX' ▸ C.psi_low hs)
    have h3 : ζ = ahead a v t := tendsto_nhds_unique (h2.mono_left h) hF
    rw [h3, ahead, back_centered C.ch (C.out_ahead ht)] at h1
    rw [C.ch.inj h1, ← hX']; exact h
  · exact absurd (C.up_real X) (hreal h)
  · exact absurd C.neg_real (hreal h)
  · exact absurd C.pos_force (hreal h)

theorem scale_mem {v M θ : ℝ≥0} (h : v < M) (hθ : θ ∈ Ioo (0 : ℝ≥0) 1) : v + θ * (M - v) ∈ Ioo v M := by
  have h0 : 0 < M - v := tsub_pos_of_lt h
  refine ⟨lt_add_of_pos_right _ (mul_pos hθ.1 h0), ?_⟩
  calc v + θ * (M - v) < v + (M - v) := by gcongr; exact mul_lt_of_lt_one_left h0 hθ.2
    _ = M := add_tsub_cancel_of_le h.le

/-- **The moving strip is good.** -/
theorem goodH (C : S08B.Cut a g ψ x y v) {e : ℝ≥0 → ℂ} (h0 : e 0 = 0) (h1 : ∃ b : ℝ, e 1 = b)
    (hi : ∀ θ ∈ Ioo (0 : ℝ≥0) 1, e θ = ahead a v (v + θ * (g.1.2 - v))) : Good H betaH e (forceAt a v : ℂ) (strip a ψ x v) := by
  have hvM : v < g.1.2 := C.mem.2
  have hτ0 : 0 < g.1.2 - v := tsub_pos_of_lt hvM
  have hfe := C.free_end
  have hcv : Convex ℝ H := convex_halfSpace_gt (f := fun z : ℂ => z.im) Complex.imLm.isLinear 0
  have hset : H \ e '' Icc 0 1 = H \ ahead a v '' Ioo v g.1.2 := by
    ext w
    refine and_congr_right fun hw => not_congr ⟨?_, ?_⟩
    · rintro ⟨θ, hθ, rfl⟩
      rcases eq_or_lt_of_le hθ.1 with h | h
      · rw [← h, h0] at hw; exact absurd hw (by simpa using ofReal_notMem 0)
      rcases eq_or_lt_of_le hθ.2 with h' | h'
      · obtain ⟨b, hb⟩ := h1
        rw [h', hb] at hw; exact absurd hw (ofReal_notMem b)
      · exact ⟨_, scale_mem hvM ⟨h, h'⟩, (hi θ ⟨h, h'⟩).symm⟩
    · rintro ⟨t, ht, rfl⟩
      have h2 : (t - v) / (g.1.2 - v) ∈ Ioo (0 : ℝ≥0) 1 :=
        ⟨div_pos (tsub_pos_of_lt ht.1) hτ0, (div_lt_one hτ0).2 (tsub_lt_tsub_right_of_le ht.1.le ht.2)⟩
      refine ⟨_, Ioo_subset_Icc_self h2, ?_⟩
      rw [hi _ h2, div_mul_cancel₀ _ hτ0.ne', add_tsub_cancel_of_le ht.1.le]
  refine ⟨C.diff, C.inj, hset ▸ C.isComp, freeEnd_near hfe (Eventually.of_forall fun n => betaH_mem _ n) (betaH_lim _), betaH_lim _,
    freeEnd_ultra hfe hcv, fun X hX y₀ hy => freeEnd_right hfe hX hy, fun X hX => ?_, ?_⟩
  · obtain ⟨s, hs, hsx⟩ := run_time C.ch g C.arc (X + x v)
    have hvs : v < s := by
      by_contra! hle
      have h2 := C.arc.run.anti.antitoneOn (a := (s : ℝ)) (b := (v : ℝ)) ⟨NNReal.coe_lt_coe.2 hs.1, NNReal.coe_lt_coe.2 hs.2⟩
        ⟨NNReal.coe_lt_coe.2 C.mem.1, NNReal.coe_lt_coe.2 C.mem.2⟩ (NNReal.coe_le_coe.2 hle)
      rw [hsx] at h2; linarith
    have h3 := C.low_ahead ⟨hvs, hs.2⟩
    rw [hsx, add_sub_cancel_right] at h3
    exact ⟨0, Or.inl rfl, _, ahead_mem C ⟨hvs, hs.2⟩, h3⟩
  · have hsc : Tendsto (fun θ : ℝ≥0 => ((v + θ * (g.1.2 - v) : ℝ≥0) : ℝ)) (𝓝[<] 1) (𝓝[<] (g.1.2 : ℝ)) := by
      have h2 := tendsto_scale (NNReal.coe_lt_coe.2 hvM)
      refine h2.congr fun θ => ?_
      rw [← NNReal.coe_sub hvM.le, Real.toNNReal_coe]; push_cast; ring
    refine ⟨0, one_pos, fun θ => x (v + θ * (g.1.2 - v) : ℝ≥0) - x v, 0, Or.inl rfl,
      (tendsto_atBot_add_const_right _ (-x v) ((S08E.Runs.atBot C.arc.run).comp hsc)).congr fun θ => (sub_eq_add_neg _ _).symm, fun θ hθ => ?_⟩
    rw [hi θ hθ]
    exact ⟨C.low_ahead (scale_mem hvM hθ), ultra_ahead C (scale_mem hvM hθ)⟩

/-! ### The displacement -/

/-- The driver after the time `r`. -/
def shfH (p : C(ℝ≥0, ℝ × ℝ)) (r : ℝ≥0) : C(ℝ≥0, ℝ × ℝ) := ⟨fun s => ((p (r + s)).1 - (p r).1, (p (r + s)).2 - (p r).1), by fun_prop⟩

theorem measurable_shfH : Measurable fun x : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 => shfH x.1 x.2 := by
  refine ContinuousMap.measurable_iff_eval.2 fun s => ?_
  have h : ∀ s : ℝ≥0, Measurable fun x : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 => x.1 (x.2 + s) := fun s =>
    measurable_at (p := fun x : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 => x.1) (t := fun x => x.2 + s) (fun t => (measurable_ev t).comp measurable_fst)
      (measurable_snd.add_const s)
  have h0 : Measurable fun x : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 => x.1 x.2 :=
    measurable_at (p := fun x : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 => x.1) (t := fun x => x.2) (fun t => (measurable_ev t).comp measurable_fst) measurable_snd
  exact ((measurable_fst.comp (h s)).sub (measurable_fst.comp h0)).prodMk ((measurable_snd.comp (h s)).sub (measurable_fst.comp h0))

/-- The moving strip at a later time, brought back. -/
theorem strip_back (C : S08B.Cut a g ψ x y v) {r : ℝ≥0} (hr : v + r < g.1.2) {z : ℂ} (hz : z ∈ S) :
    fwdMapInv (later a v) r (strip a ψ x (v + r) z) = strip a ψ x v (z + ((x (v + r : ℝ≥0) - x v : ℝ) : ℂ)) := by
  have hz1 : z + ((x (v + r : ℝ≥0) - x v : ℝ) : ℂ) ∈ S := S08E.add_mem_S _ hz
  have hin : ψ (z + ((x (v + r : ℝ≥0) - x v : ℝ) : ℂ) + x v) ∈ QuantumZipper.H \ fwdHull a.realDriver ((v : ℝ) + r) := by
    rw [← NNReal.coe_add]
    exact inside_out C.ch g hr (C.bij.mapsTo (S08E.add_mem_S _ hz1))
  obtain ⟨h1, h2⟩ := InteractingSLE.fwdMap_add_shift (cW C.ch) (W0 C.ch) v.coe_nonneg r.coe_nonneg hin
  have h3 : fwdMap a.realDriver ((v : ℝ) + r) (ψ (z + ((x (v + r : ℝ≥0) - x v : ℝ) : ℂ) + x v)) = strip a ψ x (v + r) z := by
    show _ = fwdMap a.realDriver ((v + r : ℝ≥0) : ℝ) (ψ (z + x (v + r : ℝ≥0)))
    rw [← NNReal.coe_add]
    congr 2; push_cast; ring
  rw [h3] at h2
  rw [← h2]
  exact QuantumZipper.RS.fwdMapInv_fwdMap (later_cont C) (later_zero a v) r.coe_nonneg h1

section Read
variable {Γ Γ' : Par × ℂ → ℂ}
  (R : ∀ (e : C(ℝ≥0, ℂ)) (V : ℂ) (F : ℂ → ℂ), Good H betaH e V F → ∀ z ∈ S, Γ ((e, V), z) = F z ∧ Γ' ((e, V), F z) = z)
include R

/-- The reading applied to a moving strip. -/
theorem chord_key (C : S08B.Cut a g ψ x y v) {p : C(ℝ≥0, ℝ × ℝ)} (hp : ∀ s, v + s ≤ g.1.2 → p s = Sk08.aheadH a v s) {z : ℂ} (hz : z ∈ S) :
    Γ ((eH p, VH p), z) = strip a ψ x v z ∧ Γ' ((eH p, VH p), strip a ψ x v z) = z := by
  obtain ⟨h1, -, h2, h3, h4⟩ := readH C hp
  rw [h1]
  exact R (eH p) _ _ (goodH C h2 h3 h4) z hz

/-- The displacement of the cut. -/
theorem chord_move (C : S08B.Cut a g ψ x y v) {p : C(ℝ≥0, ℝ × ℝ)} (hp : ∀ s, v + s ≤ g.1.2 → p s = Sk08.aheadH a v s)
    {r : ℝ≥0} (hr : v + r < g.1.2) {z₀ : ℂ} (hz₀ : z₀ ∈ S) :
    x v - x (v + r : ℝ≥0) = -(Γ' ((eH p, VH p), invH p r (Γ ((eH (shfH p r), VH (shfH p r)), z₀))) - z₀).re := by
  have C' : S08B.Cut a g ψ x y (v + r) := ⟨C.ch, C.arc, C.mem.1.trans_le le_self_add, hr⟩
  have hp' : ∀ s, v + r + s ≤ g.1.2 → shfH p r s = Sk08.aheadH a (v + r) s := fun s hs => by
    show ((p (r + s)).1 - (p r).1, (p (r + s)).2 - (p r).1) = _
    rw [hp (r + s) (by rw [← add_assoc]; exact hs), hp r hr.le]
    simp only [Sk08.aheadH, ← add_assoc, sub_sub_sub_cancel_right]
  have e1 := (chord_key R C' hp' hz₀).1
  have e2 := (chord_key R C hp (S08E.add_mem_S (x (v + r : ℝ≥0) - x v) hz₀)).2
  rw [e1, (readH C hp).2.1 r hr.le _ (C'.maps hz₀), strip_back C hr hz₀, e2, add_sub_cancel_left, Complex.ofReal_re]; ring

end Read

attribute [local irreducible] eH VH invH shfH

theorem measurable_GH {Γ : Par × ℂ → ℂ} (hΓ : Measurable Γ) : Measurable fun x : C(ℝ≥0, ℝ × ℝ) × ℂ => Γ ((eH x.1, VH x.1), x.2) :=
  hΓ.comp (((measurable_eH.prodMk measurable_VH).comp measurable_fst).prodMk measurable_snd)

theorem measurable_JH {Γ Γ' : Par × ℂ → ℂ} (hΓ : Measurable Γ) (hΓ' : Measurable Γ') (z₀ : ℂ) : Measurable fun x : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 =>
    -(Γ' ((eH x.1, VH x.1), invH x.1 x.2 (Γ ((eH (shfH x.1 x.2), VH (shfH x.1 x.2)), z₀))) - z₀).re := by
  have hq : Measurable fun p => (eH p, VH p) := measurable_eH.prodMk measurable_VH
  have h1 : Measurable fun x : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 => Γ ((eH (shfH x.1 x.2), VH (shfH x.1 x.2)), z₀) :=
    hΓ.comp ((hq.comp measurable_shfH).prodMk measurable_const)
  have h2 : Measurable fun x : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 => invH x.1 x.2 (Γ ((eH (shfH x.1 x.2), VH (shfH x.1 x.2)), z₀)) :=
    measurable_invH.comp (measurable_fst.prodMk (measurable_snd.prodMk h1))
  exact (Complex.measurable_re.comp ((hΓ'.comp ((hq.comp measurable_fst).prodMk h2)).sub_const z₀)).neg

/-- **The chord case.** -/
theorem chart_chord : ∃ (G : C(ℝ≥0, ℝ × ℝ) × ℂ → ℂ) (J : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 → ℝ), Measurable G ∧ Measurable J ∧
    ∀ {a : Stage} {T : ℝ≥0} {g : ArcGap a T} {ψ : ℂ → ℂ} {x y : ℝ → ℝ} {v : ℝ≥0}, S08B.Cut a g ψ x y v →
      ∀ p : C(ℝ≥0, ℝ × ℝ), (∀ s, v + s ≤ g.1.2 → p s = Sk08.aheadH a v s) →
        (∀ z ∈ S, a.centered v (ψ (z + x v)) = G (p, z)) ∧ ∀ r : ℝ≥0, v + r < g.1.2 → x v - x (v + r : ℝ≥0) = J (p, r) := by
  have hne : H ≠ univ := fun h => ofReal_notMem 0 (h ▸ mem_univ _)
  obtain ⟨Γ, Γ', hΓ, hΓ', R⟩ := exists_reading (O := H) QuantumZipper.isOpen_H measurable_betaH hne
  exact ⟨_, _, measurable_GH hΓ, measurable_JH hΓ hΓ' (((0 : ℝ) : ℂ) + (π / 2 : ℝ) * Complex.I), fun C p hp =>
    ⟨fun z hz => (chord_key R C hp hz).1.symm, fun r hr => chord_move R C hp hr (mid_mem 0)⟩⟩

end MoT.S08F
